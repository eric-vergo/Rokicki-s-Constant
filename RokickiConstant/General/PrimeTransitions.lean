/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import Mathlib.Data.Finset.Prod
import RokickiConstant.General.BitCoordinates
import RokickiConstant.General.Diophantine

/-! # Consecutive changes of prime residue in short intervals

An integer interval meeting both reduced classes modulo four contains an adjacent change.
Counting its possible starts bounds the number of intervals witnessed by each change.
Applied at the first unused prime of the binary expansion of Rokicki's constant, the same
hypothesis bounds the distance to every rational on the corresponding dyadic grid.
-/

open Finset

namespace RokickiConstant

/-- Both odd-prime residue classes occur in the open-left, closed-right interval. -/
def mixedWindow (n H : ℕ) : Prop :=
  ∃ i j : ℕ, n < oddPrime i ∧ i < j ∧ oddPrime j ≤ n + H ∧
    Real.rokickiDigit i ≠ Real.rokickiDigit j

/-- Primes in both reduced classes in the interval give the corresponding ordered digit witnesses. -/
theorem mixedWindow_of_primes {n H p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hp₁ : p % 4 = 1) (hq₃ : q % 4 = 3)
    (hpI : p ∈ Set.Ioc n (n + H)) (hqI : q ∈ Set.Ioc n (n + H)) : mixedWindow n H := by
  obtain ⟨i, rfl⟩ := exists_oddPrime_eq hp (by have := hp.two_le; omega)
  obtain ⟨j, rfl⟩ := exists_oddPrime_eq hq (by have := hq.two_le; omega)
  have hi := Real.rokickiDigit_eq_zero_iff.mpr hp₁
  have hj := Real.rokickiDigit_eq_one_iff.mpr hq₃
  rcases lt_trichotomy i j with h | h | h
  · exact ⟨i, j, hpI.1, h, hqI.2, by omega⟩
  · subst j; omega
  · exact ⟨j, i, hqI.1, h, hpI.2, by omega⟩

/-- A change is counted by its lower prime, even if its successor exceeds X. -/
noncomputable def transitionStarts (X : ℕ) : Finset ℕ := by
  classical
  exact (range (X + 1)).filter fun p ↦
    ∃ i, p = oddPrime i ∧ Real.rokickiDigit i ≠ Real.rokickiDigit (i + 1)

private theorem exists_transition_of_mixedWindow {n H : ℕ} (h : mixedWindow n H) :
    ∃ i, n < oddPrime i ∧ oddPrime (i + 1) ≤ n + H ∧
      Real.rokickiDigit i ≠ Real.rokickiDigit (i + 1) := by
  classical
  obtain ⟨i, j, hn, hij, hj, hne⟩ := h
  have hs : ∃ t, Real.rokickiDigit (i + t) ≠ Real.rokickiDigit i :=
    ⟨j - i, by rw [Nat.add_sub_of_le hij.le]; exact Ne.symm hne⟩
  let k := Nat.find hs
  have hk : Real.rokickiDigit (i + k) ≠ Real.rokickiDigit i := Nat.find_spec hs
  have hk0 : k ≠ 0 := by rintro he; simp [he] at hk
  have hklen : k ≤ j - i :=
    Nat.find_min' hs (show Real.rokickiDigit (i + (j - i)) ≠ Real.rokickiDigit i by
      rw [Nat.add_sub_of_le hij.le]; exact Ne.symm hne)
  have hprev : Real.rokickiDigit (i + (k - 1)) = Real.rokickiDigit i :=
    not_not.mp (Nat.find_min hs (show k - 1 < k by omega))
  refine ⟨i + (k - 1), hn.trans_le (oddPrime_strictMono.monotone (by omega)),
    (oddPrime_strictMono.monotone (by omega : i + (k - 1) + 1 ≤ j)).trans hj, ?_⟩
  rw [hprev, show i + (k - 1) + 1 = i + k by omega]
  exact Ne.symm hk

/-- An interval containing both classes witnesses an adjacent change inside the interval.
Each lower prime can witness at most `H` different integer starts. -/
theorem card_le_mul_transitionStarts (s : Finset ℕ) (X H : ℕ)
    (hs : ∀ n ∈ s, n + H ≤ X ∧ mixedWindow n H) :
    s.card ≤ H * (transitionStarts X).card := by
  classical
  have hex (n) (hn : n ∈ s) := exists_transition_of_mixedWindow (hs n hn).2
  let f (n : ℕ) := if hn : n ∈ s then oddPrime ((hex n hn).choose) else 0
  have hf (n) (hn : n ∈ s) : n < f n ∧ f n ≤ n + H ∧ f n ∈ transitionStarts X := by
    rw [show f n = oddPrime ((hex n hn).choose) by simp [f, hn]]
    obtain ⟨h₁, h₂, h₃⟩ := (hex n hn).choose_spec
    have hp := (oddPrime_strictMono.monotone <| Nat.le_succ ((hex n hn).choose)).trans h₂
    exact ⟨h₁, hp, mem_filter.mpr ⟨mem_range.mpr (by have := (hs n hn).1; omega),
      ⟨_, rfl, h₃⟩⟩⟩
  calc
    s.card ≤ ((range H) ×ˢ (transitionStarts X)).card := by
      apply card_le_card_of_injOn (fun n ↦ (f n - n - 1, f n))
      · intro n hn
        have h := hf n hn
        exact mem_product.mpr ⟨mem_range.mpr (by change f n - n - 1 < H; omega), h.2.2⟩
      · intro n hn m hm he
        have he₁ := congrArg Prod.fst he
        have he₂ := congrArg Prod.snd he
        change f n - n - 1 = f m - m - 1 at he₁
        change f n = f m at he₂
        have := (hf n hn).1
        have := (hf m hm).1
        omega
    _ = _ := by rw [card_product, card_range]

/-- A short interval containing both classes after the first unused prime rules out an
exceptionally close dyadic approximation with the corresponding denominator. -/
theorem le_abs_rokickiConstant_sub_dyadic_of_mixedWindow {n H : ℕ}
    (h : mixedWindow (oddPrime n) H) (a : ℤ) :
    1 / (2 : ℝ) ^ (n + H + 1) ≤ |Real.rokickiConstant - a / 2 ^ n| := by
  obtain ⟨i, j, hi, hij, hj, hne⟩ := h
  have hindex : n < i := oddPrime_strictMono.lt_iff_lt.mp hi
  have hw : ∃ t, n ≤ t ∧ oddPrime t ≤ oddPrime n + H ∧
      Real.rokickiDigit t ≠ Real.rokickiDigit n := by
    by_cases he : Real.rokickiDigit i = Real.rokickiDigit n
    · exact ⟨j, by omega, hj, fun h ↦ hne (he.trans h.symm)⟩
    · exact ⟨i, hindex.le, (oddPrime_strictMono.monotone hij.le).trans hj, he⟩
  obtain ⟨t, ht, hp, hd⟩ := hw
  have hgap := oddPrime_strictMono.add_le_nat (t - n) n
  rw [Nat.sub_add_cancel ht] at hgap
  have hd' : Real.rokickiDigit (n + (t - n)) ≠ Real.rokickiDigit n := by
    rwa [Nat.add_sub_of_le ht]
  exact (one_div_pow_le_one_div_pow_of_le (by norm_num : (1 : ℝ) ≤ 2)
    (by omega : n + (t - n) + 1 ≤ n + H + 1)).trans
    (one_div_two_pow_le_abs_tsum_sub_div_two_pow Real.rokickiDigit_le_one hd' a)

end RokickiConstant
