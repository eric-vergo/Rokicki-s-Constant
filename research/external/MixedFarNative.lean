/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.MixedFarReturn
import research.external.MixedFar
import research.external.MixedShiftSize

/-! # Height bounds for pairs in remote ternary windows -/

namespace RokickiConstant.MixedPower

theorem mixedFarPeriodLaw_proof : mixedFarPeriodLaw :=
  mixedFarPeriod_of_size mixedFarStripLaw_proof jointSizeLaw_proof

theorem mixedFarHorizontalLaw_proof : mixedFarHorizontalLaw :=
  mixedFarHorizontal_of_period mixedFarPeriodLaw_proof

theorem mixedFarReturnLaw_proof : mixedFarReturnLaw :=
  mixedFarReturn_of_period mixedFarPeriodLaw_proof

end RokickiConstant.MixedPower

#print axioms RokickiConstant.MixedPower.mixedFarPeriodLaw_proof
#print axioms RokickiConstant.MixedPower.mixedFarHorizontalLaw_proof
#print axioms RokickiConstant.MixedPower.mixedFarReturnLaw_proof
