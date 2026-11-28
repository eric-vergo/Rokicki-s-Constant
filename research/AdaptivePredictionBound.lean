/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.AdaptiveSquareResidues

/-! # The lower bound for binary prediction from adaptive rational square tests -/

open Filter Finset Real
open scoped Topology
namespace RokickiConstant.PNT.AdaptivePrediction

private theorem count_diff_le (E Y T : ℕ → Prop) (X : ℕ) :
    |(primeCount (fun p ↦ E p ∧ Y p) X : ℝ) - primeCount (fun p ↦ E p ∧ T p) X| ≤
      primeCount (fun p ↦ E p ∧ (Y p ↔ ¬T p)) X := by
  classical
  let U := (range X).filter (fun p ↦ p.Prime ∧ E p)
  let A := U.filter Y
  let B := U.filter T
  let D := U.filter (fun p ↦ Y p ↔ ¬T p)
  have ha : A ⊆ D ∪ B := by
    intro p hp
    simp only [A,D,B,mem_filter,mem_union] at *
    tauto
  have hb : B ⊆ D ∪ A := by
    intro p hp
    simp only [A,D,B,mem_filter,mem_union] at *
    tauto
  have hA : (A.card:ℝ) ≤ D.card+B.card := by exact_mod_cast (card_le_card ha).trans (card_union_le _ _)
  have hB : (B.card:ℝ) ≤ D.card+A.card := by exact_mod_cast (card_le_card hb).trans (card_union_le _ _)
  have h : |(A.card:ℝ)-B.card| ≤ D.card := abs_le.mpr ⟨by linarith,by linarith⟩
  simpa [primeCount,A,B,D,U,filter_filter,and_assoc] using h

/-- The distance from the original constant to every point on the depth-`n` dyadic grid. -/
theorem optimalError_le_grid (n : ℕ) (z : ℤ) :
    optimalError n ≤ |(z:ℝ)/2^n-rokickiConstant| := by
  have hpow : 0 < (2:ℝ)^n := by positivity
  have hr := two_pow_mul_rokickiConstant_sub_oeisA362583 n
  rw [mul_sub,mul_div_cancel₀ _ hpow.ne'] at hr
  have hdist : |(z:ℝ)/2^n-rokickiConstant| = |(z:ℝ)-2^n*rokickiConstant| / 2^n := by
    rw [← abs_of_pos hpow,← abs_div,abs_of_pos hpow,sub_div]
    congr 2
    field_simp
  rw [optimalError,one_div_pow,one_div,inv_mul_eq_div,hdist]
  apply div_le_div_of_nonneg_right _ hpow.le
  by_cases h : z ≤ (oeisA362583 n : ℤ)
  · have hz : (z:ℝ) ≤ oeisA362583 n := by exact_mod_cast h
    exact (min_le_left _ _).trans (by linarith [neg_le_abs ((z:ℝ)-2^n*rokickiConstant)])
  · have hz : (oeisA362583 n : ℝ)+1 ≤ z := by exact_mod_cast (show (oeisA362583 n:ℤ)+1≤z by omega)
    exact (min_le_right _ _).trans (by linarith [le_abs_self ((z:ℝ)-2^n*rokickiConstant)])

/-- No tree of at most n rational queries beats the sharp error, even with dependent labels. -/
theorem eventually_lt_error {n : ℕ} (t : Tree ℚˣ n) {b : ℝ} (hb : b < optimalError n) :
    ∀ᶠ X in atTop, b < error t X := by
  obtain ⟨z,hz⟩ := exists_dyadic_acceptance t
  have hT := tendsto_leastNonresidue_mod_four
  have h := (hz.sub hT).abs.eventually_const_lt (hb.trans_le (optimalError_le_grid n z))
  filter_upwards [h] with X hX
  apply lt_of_lt_of_le hX
  let E := fun p ↦ 2 < p ∧ 2 < leastNonresidue p
  let Y := fun p ↦ t.run (fun q ↦ rationalSquare q p) = true
  let T := fun p ↦ leastNonresidue p % 4 = 3
  change |(primeCount (fun p ↦ E p ∧ Y p) X : ℝ)/primeCount E X -
    (primeCount (fun p ↦ 2<p ∧ 2<leastNonresidue p ∧ T p) X : ℝ)/primeCount E X| ≤ _
  simp only [← sub_div,abs_div,abs_of_nonneg (show (0:ℝ) ≤ primeCount E X by positivity)]
  have h := div_le_div_of_nonneg_right (count_diff_le E Y T X) (Nat.cast_nonneg (primeCount E X))
  simpa [error,E,Y,T,and_assoc] using h

end RokickiConstant.PNT.AdaptivePrediction
