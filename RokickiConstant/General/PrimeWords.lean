/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import RokickiConstant.General.Decoding

/-! # Recurrent words at the ends of runs in the original prime digits -/

open Filter

namespace RokickiConstant

/-- Starting inside a run of length `L`, take the first subsequent change of digit. -/
theorem exists_run_before_change {d : ℕ → ℕ} {c n L : ℕ}
    (h : ∀ i < L, d (n + i) = c) (hchange : ∃ k, d (n + k) ≠ c) :
    ∃ m ≥ n, (∀ i < L, d (m + i) = c) ∧ d (m + L) ≠ c := by
  classical
  let k := Nat.find hchange
  have he := Nat.find_spec hchange
  have hmin (t : ℕ) (ht : t < k) : d (n + t) = c := by
    by_contra hc
    exact (Nat.not_le_of_lt ht) (Nat.find_min' hchange hc)
  have hk : L ≤ k := by
    by_contra! hlt
    exact he (h _ hlt)
  refine ⟨n + (k - L), by omega, fun i hi ↦ ?_, ?_⟩
  · rw [Nat.add_assoc]
    exact hmin _ (by omega)
  · rwa [show n + (k - L) + L = n + Nat.find hchange by omega]

/-- Arbitrarily late starts of the constant word force infinitely many occurrences of that word
followed immediately by the other digit, provided the digit changes arbitrarily late. -/
theorem frequently_run_before_change {d : ℕ → ℕ} {c L : ℕ}
    (h : ∃ᶠ n in atTop, ∀ i < L, d (n + i) = c)
    (hc : ∃ᶠ n in atTop, d n ≠ c) :
    ∃ᶠ n in atTop, (∀ i < L, d (n + i) = c) ∧ d (n + L) ≠ c := by
  rw [frequently_atTop] at h hc ⊢
  intro N
  obtain ⟨n, hn, hd⟩ := h N
  obtain ⟨t, ht, hne⟩ := hc n
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  obtain ⟨m, hm, he⟩ := exists_run_before_change hd ⟨k, hne⟩
  exact ⟨m, hn.trans hm, he⟩

/-- Arbitrarily late runs also occur immediately after a differing digit. -/
theorem frequently_change_before_run {d : ℕ → ℕ} {c L : ℕ}
    (h : ∃ᶠ n in atTop, ∀ i < L, d (n + i) = c)
    (hc : ∃ᶠ n in atTop, d n ≠ c) :
    ∃ᶠ m in atTop, d m ≠ c ∧ ∀ i < L, d (m + 1 + i) = c := by
  classical
  rw [frequently_atTop] at h hc ⊢
  intro N
  obtain ⟨s, hs, hds⟩ := hc N
  obtain ⟨n, hn, hd⟩ := h (s + 1)
  let P (m : ℕ) := m < n ∧ d m ≠ c
  have hs' : P s := ⟨by omega, hds⟩
  let m := Nat.findGreatest P n
  have hm : P m := Nat.findGreatest_spec (by omega : s ≤ n) hs'
  refine ⟨m, hs.trans (Nat.le_findGreatest (by omega : s ≤ n) hs'), hm.2, fun i hi ↦ ?_⟩
  by_cases ht : m + 1 + i < n
  · by_contra hne
    have := Nat.le_findGreatest ht.le (show P (m + 1 + i) from ⟨ht, hne⟩)
    change m + 1 + i ≤ m at this
    omega
  · have hm' := hm.1
    convert hd (m + 1 + i - n) (by omega) using 2
    omega

/-- The pairs `01` and `10` each occur arbitrarily far out, using only nonperiodicity. -/
theorem frequently_rokickiDigit_transition {c : ℕ} (hc : c ≤ 1) :
    ∃ᶠ n in atTop, Real.rokickiDigit n = c ∧ Real.rokickiDigit (n + 1) = 1 - c := by
  have hz : ∃ᶠ n in atTop, Real.rokickiDigit n ≠ 0 :=
    frequently_atTop.mpr Real.rokickiDigit_frequently_ne_zero
  have ho : ∃ᶠ n in atTop, Real.rokickiDigit n ≠ 1 :=
    frequently_atTop.mpr Real.rokickiDigit_frequently_ne_one
  have both : (∃ᶠ n in atTop, Real.rokickiDigit n = c) ∧
      (∃ᶠ n in atTop, Real.rokickiDigit n ≠ c) := by
    interval_cases c
    · exact ⟨ho.mono (fun n hn ↦ by have := Real.rokickiDigit_le_one n; omega), hz⟩
    · exact ⟨hz.mono (fun n hn ↦ by have := Real.rokickiDigit_le_one n; omega), ho⟩
  have hrun : ∃ᶠ n in atTop, ∀ i < 1, Real.rokickiDigit (n + i) = c :=
    both.1.mono fun n hn i hi ↦ by simpa [show i = 0 by omega] using hn
  apply (frequently_run_before_change hrun both.2).mono
  intro n hn
  have hn' := hn.2
  exact ⟨by simpa using hn.1 0 Nat.zero_lt_one, by
    have := Real.rokickiDigit_le_one (n + 1)
    omega⟩

/-- The primes 3, 5 and 7 exhibit the word 101. -/
theorem rokickiDigit_word_101 :
    Real.rokickiDigit 0 = 1 ∧ Real.rokickiDigit 1 = 0 ∧ Real.rokickiDigit 2 = 1 := by
  norm_num [Real.rokickiDigit, Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five,
    Nat.nth_prime_three_eq_seven]

/-- The primes 29, 31 and 37 exhibit the word 010. -/
theorem rokickiDigit_word_010 :
    Real.rokickiDigit 8 = 0 ∧ Real.rokickiDigit 9 = 1 ∧ Real.rokickiDigit 10 = 0 := by
  have h₁ : Nat.nth Nat.Prime 9 = 29 := Nat.nth_count (by decide : Nat.Prime 29)
  have h₂ : Nat.nth Nat.Prime 10 = 31 := Nat.nth_count (by decide : Nat.Prime 31)
  have h₃ : Nat.nth Nat.Prime 11 = 37 := Nat.nth_count (by decide : Nat.Prime 37)
  norm_num [Real.rokickiDigit, h₁, h₂, h₃]

end RokickiConstant
