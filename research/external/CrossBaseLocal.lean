/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseLocal
import research.CrossBaseLocalWord
import research.external.CrossBaseRelations

/-! # An exact local test and a seven-bit obstruction on actual primes -/

namespace RokickiConstant.External

open CrossBase CrossBase.Sync

private theorem runs_zero : ∀ K, ∃ n, ∀ j < K, Real.rokickiDigit (n + j) = 0 :=
  (consecutivePrimesRuns_four (.inl rfl)).exists_forall_lt_rokickiDigit_eq
    fun _ ↦ Real.rokickiDigit_eq_zero_iff

private theorem runs_one : ∀ K, ∃ n, ∀ j < K, Real.rokickiDigit (n + j) = 1 :=
  (consecutivePrimesRuns_four (.inr rfl)).exists_forall_lt_rokickiDigit_eq
    fun _ ↦ Real.rokickiDigit_eq_one_iff

/-- The sign s=1 means the difference, s=-1 the sum. The periodicity
test makes no assumption on the denominator of the intercept. -/
theorem three_mul_sub_digitSeries_fourth_rational_iff (s : ℤ) (hs : s = 1 ∨ s = -1) :
    (∃ r : ℚ, 3 * Real.rokickiConstant - s * (digitSeries (4 : ℂ)⁻¹).re = r) ↔
      binaryPeriod Real.rokickiDigit s := by
  rw [← show ((4 : ℕ) : ℂ) = 4 by norm_num, digitSeries_inv_natCast, Complex.ofReal_re]
  simpa only [binaryTail_zero, expansionTail_zero, Real.rokickiConstant,
    Real.rokickiConstantBase] using
    localLaw_proof _ s Real.rokickiDigit_le_one hs runs_zero runs_one

/-- An occurrence of 0010010 or 1101101 limits the dyadic exponent
for every odd factor, with no reduction hypothesis. -/
theorem three_mul_add_sub_digitSeries_fourth_obstruction (Q t : ℕ) (A : ℤ) (ho : Odd Q)
    (he : 3 * Real.rokickiConstant + (digitSeries (4 : ℂ)⁻¹).re = A / (2 ^ t * Q) ∨
      3 * Real.rokickiConstant - (digitSeries (4 : ℂ)⁻¹).re = A / (2 ^ t * Q)) :
    ∀ j, obstruction Real.rokickiDigit j → j < t := by
  rw [← show ((4 : ℕ) : ℂ) = 4 by norm_num, digitSeries_inv_natCast, Complex.ofReal_re] at he
  rcases he with he | he
  · refine word_grid (s := -1) (A := A) Real.rokickiDigit_le_one (.inr rfl) ho
      runs_zero runs_one ?_
    simpa [binaryTail_zero, expansionTail_zero, Real.rokickiConstant,
      Real.rokickiConstantBase] using he
  · refine word_grid (s := 1) (A := A) Real.rokickiDigit_le_one (.inl rfl) ho
      runs_zero runs_one ?_
    simpa [binaryTail_zero, expansionTail_zero, Real.rokickiConstant,
      Real.rokickiConstantBase] using he

/-- Recurrence of either word would exclude both signed rational offsets. -/
theorem irrational_three_mul_add_sub_digitSeries_fourth_of_obstruction
    (h : ∀ N, ∃ j ≥ N, obstruction Real.rokickiDigit j) :
    Irrational (3 * Real.rokickiConstant + (digitSeries (4 : ℂ)⁻¹).re) ∧
    Irrational (3 * Real.rokickiConstant - (digitSeries (4 : ℂ)⁻¹).re) := by
  have aux (s : ℤ) (hs : s = 1 ∨ s = -1) :
      Irrational (3 * Real.rokickiConstant - s * (digitSeries (4 : ℂ)⁻¹).re) := by
    rintro ⟨r, hr⟩
    obtain ⟨w, N, _, -, hw, -, he⟩ :=
      (three_mul_sub_digitSeries_fourth_rational_iff s hs).mp ⟨r, hr.symm⟩
    obtain ⟨j, hj, h'⟩ := h (2 * N)
    refine (not_lt.mpr hj) (no_word Real.rokickiDigit_le_one hs ?_ j h')
    intro i hi
    rw [he _ (by omega), Set.mem_Icc]
    exact_mod_cast (show 0 ≤ w i ∧ w i ≤ 1 from ⟨by omega, hw i⟩)
  exact ⟨by simpa using aux (-1) (.inr rfl), by simpa using aux 1 (.inl rfl)⟩

end RokickiConstant.External

#print axioms RokickiConstant.External.three_mul_sub_digitSeries_fourth_rational_iff
#print axioms RokickiConstant.External.three_mul_add_sub_digitSeries_fourth_obstruction
#print axioms RokickiConstant.External.irrational_three_mul_add_sub_digitSeries_fourth_of_obstruction
