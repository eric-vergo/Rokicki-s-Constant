/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.external.MixedSubspace
import research.BlockSum

/-! # Two early pairs of prime blocks with close sums suffice for transcendence -/

namespace RokickiConstant.MixedPower

theorem blockSumTestLaw_proof : blockSumTestLaw :=
  fun h ↦ mixedOccurrenceLaw_proof (blockSumApproximationLaw_proof h)

end RokickiConstant.MixedPower

#print axioms RokickiConstant.MixedPower.blockSumTestLaw_proof
