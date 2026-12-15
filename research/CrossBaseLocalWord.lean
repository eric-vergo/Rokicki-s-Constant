/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseLocalGrid

/-! # A seven-digit obstruction for every odd denominator -/

namespace RokickiConstant.CrossBase.Sync

/-- Two copies of 0010 or its complement cover both parities. -/
def obstruction (d : ℕ → ℕ) (j : ℕ) : Prop :=
  has0010010 d j ∨ has0010010 (fun i ↦ 1 - d i) j

theorem aligned (d : ℕ → ℕ) (s : ℤ) (hd : ∀ i, d i ≤ 1) (hs : s = 1 ∨ s = -1)
    (i : ℕ) (hc : correction d s i ∈ Set.Icc 0 1) :
    ¬ has0010 d (2 * i) ∧ ¬ has0010 (fun j ↦ 1 - d j) (2 * i) := by
  have h : -1 ≤ defect d i ∧ defect d i ≤ 1 := by
    have := hd i
    rw [Set.mem_Icc, correction] at hc
    rcases hs with rfl | rfl <;> omega
  have h₀ := hd (2 * i)
  have h₁ := hd (2 * i + 1)
  have h₂ := hd (2 * i + 2)
  have h₃ := hd (2 * i + 3)
  unfold defect state tag at h
  rw [show 2 * (i + 1) = 2 * i + 2 by omega] at h
  constructor
  · rintro ⟨hx, hy, hu, hv⟩
    simp [hx, hy, hu, hv] at h
  · rintro ⟨hx, hy, hu, hv⟩
    change 1 - d (2 * i) = 0 at hx
    change 1 - d (2 * i + 1) = 0 at hy
    change 1 - d (2 * i + 2) = 1 at hu
    change 1 - d (2 * i + 3) = 0 at hv
    simp [show d (2 * i) = 1 by omega, show d (2 * i + 1) = 1 by omega,
      show d (2 * i + 2) = 0 by omega, show d (2 * i + 3) = 1 by omega] at h

theorem no_word {d : ℕ → ℕ} {s : ℤ} {t : ℕ} (hd : ∀ i, d i ≤ 1) (hs : s = 1 ∨ s = -1)
    (hc : ∀ i, t ≤ 2 * i → correction d s i ∈ Set.Icc 0 1) :
    ∀ j, obstruction d j → j < t := by
  intro j hj
  by_contra! ht
  obtain ⟨i, hi⟩ : ∃ i : ℕ, 2 * i = j ∨ 2 * i = j + 3 := by
    by_cases h : 2 ∣ j
    · exact ⟨j / 2, by omega⟩
    · exact ⟨(j + 3) / 2, by omega⟩
  have hh := aligned d s hd hs i (hc _ (by omega))
  rcases hi with h | h <;> rw [h] at hh <;>
    rcases hj with h' | h' <;>
      first | exact hh.1 h'.1 | exact hh.1 h'.2 | exact hh.2 h'.1 | exact hh.2 h'.2

/-- The odd factor may be arbitrary, and the dyadic shift need not be minimal. -/
theorem correction_grid {d : ℕ → ℕ} {s A : ℤ} {t Q : ℕ} (hd : ∀ i, d i ≤ 1)
    (hs : s = 1 ∨ s = -1) (ho : Odd Q)
    (h₀ : ∀ K, ∃ n, ∀ j < K, d (n + j) = 0)
    (h₁ : ∀ K, ∃ n, ∀ j < K, d (n + j) = 1)
    (hr : 3 * binaryTail d 0 - s * expansionTail 4 d 0 = A / (2 ^ t * Q)) :
    ∀ i, t ≤ 2 * i → correction d s i ∈ Set.Icc 0 1 := by
  let r : ℚ := A / (2 ^ t * Q)
  have hr' : (r : ℝ) = A / (2 ^ t * Q) := by simp [r]
  let L := Q.totient
  have hL : 0 < L := Nat.totient_pos.mpr ho.pos
  have hdvd : Q ∣ 2 ^ (2 * L) - 1 := by
    apply dvd_trans _ (Nat.pow_sub_one_dvd_pow_sub_one 2 (dvd_mul_left L 2))
    exact (Nat.modEq_iff_dvd' Nat.one_le_two_pow).mp
      (Nat.ModEq.pow_totient (Nat.coprime_two_left.mpr ho)).symm
  obtain ⟨k, hk⟩ := hdvd
  have hg : ∃ z : ℤ, (2 : ℝ) ^ t * (2 ^ (2 * L) - 1) * r = z := by
    have hQ : (Q : ℝ) ≠ 0 := by exact_mod_cast ho.pos.ne'
    have hpos : 1 ≤ 2 ^ (2 * L) := Nat.one_le_two_pow
    have h : (2 : ℝ) ^ (2 * L) - 1 = Q * k := by exact_mod_cast hk
    refine ⟨A * k, ?_⟩
    rw [hr', h]
    push_cast
    field_simp
  obtain ⟨w, hw, -, h⟩ := grid hd hs h₀ h₁ (hr.trans hr'.symm) hL hg
  intro i hi
  rw [h _ hi, Set.mem_Icc]
  exact_mod_cast (show 0 ≤ w i ∧ w i ≤ 1 from ⟨by omega, hw i⟩)

/-- An occurrence of either forbidden word forces a strictly larger
dyadic exponent, regardless of the odd factor of the denominator. -/
theorem word_grid {d : ℕ → ℕ} {s A : ℤ} {t Q : ℕ} (hd : ∀ i, d i ≤ 1)
    (hs : s = 1 ∨ s = -1) (ho : Odd Q)
    (h₀ : ∀ K, ∃ n, ∀ j < K, d (n + j) = 0)
    (h₁ : ∀ K, ∃ n, ∀ j < K, d (n + j) = 1)
    (hr : 3 * binaryTail d 0 - s * expansionTail 4 d 0 = A / (2 ^ t * Q)) :
    ∀ j, obstruction d j → j < t := by
  exact no_word hd hs (correction_grid hd hs ho h₀ h₁ hr)

theorem wordRestriction_proof : wordRestriction := by
  intro d s A t Q hd hs ho h₀ h₁ hr j hj
  exact word_grid hd hs ho h₀ h₁ hr j (.inl hj)

end RokickiConstant.CrossBase.Sync

#print axioms RokickiConstant.CrossBase.Sync.word_grid
#print axioms RokickiConstant.CrossBase.Sync.wordRestriction_proof
