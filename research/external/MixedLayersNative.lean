/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.MixedLayerCount
import research.MixedLayerReturn
import research.external.MixedFarNative

/-! # Layer bounds at the actual error tolerance for the original value -/

namespace RokickiConstant.MixedPower

theorem mixedLayerLaw_proof : mixedLayerLaw :=
  mixedLayer_of_grid Stammer.proportionalGridLaw_proof jointSizeLaw_proof

theorem mixedLayerClusterLaw_proof : mixedLayerClusterLaw :=
  mixedLayerCluster_of_vectors mixedLayerLaw_proof

end RokickiConstant.MixedPower

#print axioms RokickiConstant.MixedPower.mixedLayerLaw_proof
#print axioms RokickiConstant.MixedPower.mixedLayerClusterLaw_proof
