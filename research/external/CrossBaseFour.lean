/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseFour
import research.external.CrossBaseLocal

/-! # Four words and the signed toggle obstruction for the prime digits -/

namespace RokickiConstant.External

open CrossBase CrossBase.Sync Real

/-- A rational offset at any odd factor forces the word and toggle
rules at the exact threshold t, even when A and Q share a factor. -/
theorem three_mul_sub_digitSeries_fourth_local_rules (s A : ℤ) (t Q : ℕ)
    (hs : s = 1 ∨ s = -1) (ho : Odd Q)
    (he : 3 * rokickiConstant - s * (digitSeries (4 : ℂ)⁻¹).re = A / (2 ^ t * Q)) :
    (∀ j, fourWords rokickiDigit j → j < t) ∧ toggleLaw rokickiDigit s t := by
  rw [← show ((4 : ℕ) : ℂ) = 4 by norm_num, digitSeries_inv_natCast, Complex.ofReal_re] at he
  have hh := correction_grid (s := s) (A := A) (t := t) rokickiDigit_le_one hs ho
    ((consecutivePrimesRuns_four (.inl rfl)).exists_forall_lt_rokickiDigit_eq
      fun _ ↦ rokickiDigit_eq_zero_iff)
    ((consecutivePrimesRuns_four (.inr rfl)).exists_forall_lt_rokickiDigit_eq
      fun _ ↦ rokickiDigit_eq_one_iff) (by
        simpa only [binaryTail_zero, expansionTail_zero, rokickiConstant,
          rokickiConstantBase] using he)
  exact ⟨no_four rokickiDigit_le_one hs hh, signed_toggle rokickiDigit_le_one hs hh⟩

private theorem irrational_of_failure {s : ℤ} (hs : s = 1 ∨ s = -1)
    (h : ∀ t, (∀ j, fourWords rokickiDigit j → j < t) → toggleLaw rokickiDigit s t → False) :
    Irrational (3 * rokickiConstant - s * (digitSeries (4 : ℂ)⁻¹).re) := by
  rintro ⟨r, hr⟩
  obtain ⟨w, N, _, -, hw, -, he⟩ :=
    (three_mul_sub_digitSeries_fourth_rational_iff s hs).mp ⟨r, hr.symm⟩
  have hh (i : ℕ) (hi : 2 * N ≤ 2 * i) : correction rokickiDigit s i ∈ Set.Icc 0 1 := by
    rw [he _ (by omega), Set.mem_Icc]
    exact_mod_cast (show 0 ≤ w i ∧ w i ≤ 1 from ⟨by omega, hw i⟩)
  exact h _ (no_four rokickiDigit_le_one hs hh) (signed_toggle rokickiDigit_le_one hs hh)

/-- Arbitrarily late starts in the union suffice, without a frequency assumption. -/
theorem irrational_three_mul_add_sub_digitSeries_fourth_of_four
    (h : ∀ N, ∃ j ≥ N, fourWords rokickiDigit j) :
    Irrational (3 * rokickiConstant + (digitSeries (4 : ℂ)⁻¹).re) ∧
    Irrational (3 * rokickiConstant - (digitSeries (4 : ℂ)⁻¹).re) := by
  have hf (s : ℤ) (hs : s = 1 ∨ s = -1) :
      Irrational (3 * rokickiConstant - s * (digitSeries (4 : ℂ)⁻¹).re) := by
    apply irrational_of_failure hs
    intro t ht _
    obtain ⟨j, hj, hw⟩ := h t
    exact (not_lt.mpr hj) (ht j hw)
  exact ⟨by simpa using hf (-1) (.inr rfl), by simpa using hf 1 (.inl rfl)⟩

/-- For the sum, recurring agreement on toggles suffices. For the
difference, recurring disagreement suffices. -/
theorem irrational_three_mul_sub_digitSeries_fourth_of_toggles (s : ℤ) (hs : s = 1 ∨ s = -1)
    (h : ∀ N, ∃ i ≥ N, rokickiDigit (2 * i) ≠ rokickiDigit (2 * i + 2) ∧
      (rokickiDigit i = rokickiDigit (2 * i + 1) ↔ s = -1)) :
    Irrational (3 * rokickiConstant - s * (digitSeries (4 : ℂ)⁻¹).re) := by
  apply irrational_of_failure hs
  intro t _ ht
  obtain ⟨i, hi, h₀, h₁⟩ := h t
  have h₂ := ht i (by omega) h₀
  omega

end RokickiConstant.External

#print axioms RokickiConstant.External.three_mul_sub_digitSeries_fourth_local_rules
#print axioms RokickiConstant.External.irrational_three_mul_add_sub_digitSeries_fourth_of_four
#print axioms RokickiConstant.External.irrational_three_mul_sub_digitSeries_fourth_of_toggles
