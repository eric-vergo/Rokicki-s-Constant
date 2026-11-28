/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseMeasurementGap
import research.FoldedErrorNormality

/-! # Normality of the actual prime digits tested by seeded measurement gaps -/

open Filter Topology Real

namespace RokickiConstant.CrossBase

/-- The normalized gap differs from the folded actual error by a quantity tending to zero. -/
theorem exists_scaled_gap_sub_folded_tendsto_zero {b : ℕ} (hb : 3 ≤ b) : ∃ S : ℕ,
    Tendsto (fun N : ℕ ↦ ((b:ℝ)-2)/(b-1) * 2^N * measurementGap b S N -
      foldedTail rokickiDigit N) atTop (𝓝 0) := by
  obtain ⟨S,_,h⟩ := measurementGapLaw_proof b hb
  refine ⟨S,?_⟩
  let c := 2*((b:ℝ)-1)/(b-2)
  have hb' : (3:ℝ) ≤ b := by exact_mod_cast hb
  have hc : 0 < c := div_pos (mul_pos (by norm_num) (by linarith)) (by linarith)
  let r := fun N ↦ measurementGap b S N / PNT.optimalError N / c - 1
  change Tendsto _ _ (𝓝 c) at h
  have hr : Tendsto r atTop (𝓝 0) := by
    simpa [r,div_self hc.ne'] using (h.div_const c).sub_const 1
  have he (N : ℕ) : foldedTail rokickiDigit N = 2*2^N*PNT.optimalError N := by
    unfold foldedTail PNT.optimalError
    rw [← mul_assoc, mul_assoc 2 ((2:ℝ)^N),← mul_pow]
    norm_num
  have hident (N : ℕ) : ((b:ℝ)-2)/(b-1) * 2^N * measurementGap b S N -
      foldedTail rokickiDigit N = r N * foldedTail rokickiDigit N := by
    rw [he]; dsimp [r,c]
    field_simp [(optimalError_pos N).ne',show (b:ℝ)-2 ≠ 0 by linarith,
      show (b:ℝ)-1 ≠ 0 by linarith]
  simp_rw [hident]
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((tendsto_zero_iff_abs_tendsto_zero _).mp hr) (fun _ ↦ abs_nonneg _)
  intro N
  change |r N * foldedTail rokickiDigit N| ≤ |r N|
  rw [abs_mul]
  apply mul_le_of_le_one_right (abs_nonneg _)
  have hE := binaryTail_mem_Icc rokickiDigit_le_one N
  unfold foldedTail
  rw [abs_of_nonneg (mul_nonneg (by norm_num) (le_min hE.1 (by linarith [hE.2])))]
  linarith [min_le_left (binaryTail rokickiDigit N) (1-binaryTail rokickiDigit N),
    min_le_right (binaryTail rokickiDigit N) (1-binaryTail rokickiDigit N)]

/-- Uniform folded original prime-prediction errors are equivalent to normality of rho. -/
theorem unitUniform_folded_rokicki_iff_isNormal :
    UnitUniform (foldedTail rokickiDigit) ↔ rokickiConstant.IsNormal 2 := by
  rw [isNormal_rokickiConstant_iff_isNormalSeq]
  exact foldedTailNormalityLaw_proof _ rokickiDigit_le_one

/-- Uniform distribution of the normalized gaps is equivalent to actual binary normality. -/
theorem measurementNormalityLaw_proof : measurementNormalityLaw := by
  intro b hb
  obtain ⟨S,hS⟩ := exists_scaled_gap_sub_folded_tendsto_zero hb
  refine ⟨S,?_⟩
  rw [isNormal_rokickiConstant_iff_isNormalSeq,← foldedTailNormalityLaw_proof _ rokickiDigit_le_one]
  constructor
  · intro h
    apply h.of_sub_tendsto_zero
    simpa only [neg_sub,neg_zero] using hS.neg
  · exact fun h ↦ h.of_sub_tendsto_zero hS

#print axioms measurementNormalityLaw_proof

end RokickiConstant.CrossBase
