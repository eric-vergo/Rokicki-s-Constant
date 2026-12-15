/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.SignedBlock
import research.external.ProportionalGrid

/-! # Unconditional restrictions on signed sums of the actual prime digits -/

namespace RokickiConstant.MixedPower

theorem signedBlockLaw_proof : signedBlockLaw :=
  signedBlock_of_grid Stammer.proportionalGridLaw_proof

theorem blockSumOrderLaw_proof : blockSumOrderLaw :=
  blockSumOrder_of_signedBlock signedBlockLaw_proof

end RokickiConstant.MixedPower

#print axioms RokickiConstant.MixedPower.signedBlockLaw_proof
#print axioms RokickiConstant.MixedPower.blockSumOrderLaw_proof
