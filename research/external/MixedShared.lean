/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.MixedShared
import research.external.ProportionalGrid

/-! # Common restrictions across unrelated ternary windows -/

namespace RokickiConstant.MixedPower

theorem mixedSharedLaw_proof : mixedSharedLaw :=
  mixedShared_of_grid Stammer.proportionalGridLaw_proof

theorem mixedDisplacementLaw_proof : mixedDisplacementLaw :=
  mixedDisplacement_of_grid Stammer.proportionalGridLaw_proof

theorem mixedEdgeExclusionLaw_proof : mixedEdgeExclusionLaw :=
  mixedEdgeExclusion_of_displacement mixedDisplacementLaw_proof

end RokickiConstant.MixedPower

#print axioms RokickiConstant.MixedPower.mixedSharedLaw_proof
#print axioms RokickiConstant.MixedPower.mixedDisplacementLaw_proof
#print axioms RokickiConstant.MixedPower.mixedEdgeExclusionLaw_proof
