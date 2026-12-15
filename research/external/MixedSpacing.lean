/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.MixedSpacing
import research.MixedSpacingTransfer
import research.MixedJoint
import research.MixedJointTransfer
import research.external.ProportionalGrid

/-! # The spacing obstruction at the actual odd-prime digits -/

namespace RokickiConstant.MixedPower

theorem shiftSpacingLaw_proof : shiftSpacingLaw :=
  shiftSpacing_of_grid Stammer.proportionalGridLaw_proof

theorem returnSpacing_of_shiftSize : shiftSizeLaw → returnSpacingLaw :=
  returnSpacing_of_size shiftSpacingLaw_proof

theorem paddedSpacingLaw_proof : paddedSpacingLaw :=
  paddedSpacing_of_grid Stammer.proportionalGridLaw_proof

theorem jointSpacing_of_jointSize : jointSizeLaw → jointSpacingLaw :=
  jointSpacing_of_size paddedSpacingLaw_proof

end RokickiConstant.MixedPower

#print axioms RokickiConstant.MixedPower.shiftSpacingLaw_proof
#print axioms RokickiConstant.MixedPower.returnSpacing_of_shiftSize
#print axioms RokickiConstant.MixedPower.paddedSpacingLaw_proof
#print axioms RokickiConstant.MixedPower.jointSpacing_of_jointSize
