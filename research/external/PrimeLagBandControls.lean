/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.external.PrimeLagFourthPrefix

/-! # Signature and nondegeneracy checks for the four-thirds bound -/

namespace RokickiConstant.MarkedMoments

#print primeLagFourthLaw
#print fixedLagFourthLaw
#print lagCount
#print Lag.Band.works
#print Lag.Band.parameterLaw

theorem Lag.Band.parameter_controls :
    (8:ℝ)^((4:ℝ)/3) = 16 ∧ (1:ℝ)^((4:ℝ)/3) = 1 ∧
    (1:ℝ)/10000 * 140001 > 14 ∧ (1:ℝ)/504 * 42 * 4 = 1/3 := by
  refine ⟨?_,Real.one_rpow _,by norm_num,by norm_num⟩
  rw [show (8:ℝ) = (2:ℝ)^(3:ℕ) by norm_num,← Real.rpow_natCast_mul (by norm_num)]
  norm_num [show (3:ℝ) * (4/3) = ((4:ℕ):ℝ) by norm_num,Real.rpow_natCast]

end RokickiConstant.MarkedMoments
#print axioms RokickiConstant.MarkedMoments.Lag.Band.parameter_controls
