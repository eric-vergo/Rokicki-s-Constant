/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.external.PrimeLagNearLinear

/-! # Signature and margin checks for the even orders -/

namespace RokickiConstant.MarkedMoments

#print primeLagEvenLaw
#print primeLagNearLinearLaw
#print fixedLagNearLinearLaw
#print Lag.Band.level
#print Lag.Band.High.sized
#print Lag.Band.High.sizedLaw

theorem Lag.Band.High.width_control {r : ℕ} (hr : 2 ≤ r) :
    ((112896*r:ℕ):ℝ) * ((1/(504*(r:ℝ)))/16) = 14 ∧
      (1:ℝ)/(252*r) * 42 * (2*r) = 1/3 := by
  have hp : 0 < (r:ℝ) := by positivity
  push_cast
  constructor <;> field_simp <;> ring

theorem Lag.Band.High.exponent_control :
    (112896:ℝ)/8064 = 14 ∧
    (2*(2:ℝ))/(2*2-1) = 1 + 1/3 ∧ (2*(3:ℝ))/(2*3-1) = 1 + 1/5 ∧
    (2*(51:ℝ))/(2*51-1) < 1 + 1/100 ∧
    (1:ℝ)^((2*(3:ℝ))/(2*3-1)) = 1 ∧ (32:ℝ)^((2*(3:ℝ))/(2*3-1)) = 64 := by
  refine ⟨by norm_num,by norm_num,by norm_num,by norm_num,Real.one_rpow _,?_⟩
  rw [show (32:ℝ) = (2:ℝ)^(5:ℕ) by norm_num,← Real.rpow_natCast_mul (by norm_num)]
  norm_num [show (5:ℝ) * (6/5) = ((6:ℕ):ℝ) by norm_num,Real.rpow_natCast]

end RokickiConstant.MarkedMoments
#print axioms RokickiConstant.MarkedMoments.Lag.Band.High.width_control
#print axioms RokickiConstant.MarkedMoments.Lag.Band.High.exponent_control
