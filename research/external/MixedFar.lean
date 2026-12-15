/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.MixedFar
import research.external.ProportionalGrid

/-! # Height bounds for pairs in remote ternary windows -/

namespace RokickiConstant.MixedPower

theorem mixedFarStripLaw_proof : mixedFarStripLaw :=
  mixedFarStrip_of_grid Stammer.proportionalGridLaw_proof

theorem mixedFarLaw_proof : mixedFarLaw :=
  mixedFar_of_strip mixedFarStripLaw_proof

end RokickiConstant.MixedPower

#print axioms RokickiConstant.MixedPower.mixedFarStripLaw_proof
#print axioms RokickiConstant.MixedPower.mixedFarLaw_proof
