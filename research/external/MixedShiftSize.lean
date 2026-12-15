/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.MixedShiftSize
import research.external.MixedSubspace

/-! # Unconditional size of the binary–ternary multiplier -/

namespace RokickiConstant.MixedPower

theorem jointSizeLaw_proof : jointSizeLaw :=
  jointSize_of_subspace oneFormSubspace_proof

theorem shiftSizeLaw_proof : shiftSizeLaw :=
  shiftSize_of_subspace oneFormSubspace_proof

end RokickiConstant.MixedPower

#print axioms RokickiConstant.MixedPower.shiftSizeLaw_proof
#print axioms RokickiConstant.MixedPower.jointSizeLaw_proof
