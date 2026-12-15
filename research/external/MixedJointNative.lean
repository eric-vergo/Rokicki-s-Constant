/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.external.MixedSpacing
import research.external.MixedShiftSize

/-! # Unconditional two-point exclusion with the actual multiplier tolerance -/

namespace RokickiConstant.MixedPower

theorem returnSpacingLaw_proof : returnSpacingLaw :=
  returnSpacing_of_shiftSize shiftSizeLaw_proof

theorem jointSpacingLaw_proof : jointSpacingLaw :=
  jointSpacing_of_jointSize jointSizeLaw_proof

end RokickiConstant.MixedPower

#print axioms RokickiConstant.MixedPower.returnSpacingLaw_proof
#print axioms RokickiConstant.MixedPower.jointSpacingLaw_proof
