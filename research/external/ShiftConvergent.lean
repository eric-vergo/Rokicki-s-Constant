/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.ShiftBand
import research.ShiftReduction
import research.external.WideOrder

/-! # The signed-shift criterion for the original prime reading -/

namespace RokickiConstant.MixedPower

theorem shiftTestLaw_proof : shiftTestLaw :=
  shiftTest_of_lower weightedLowerLaw_proof

end RokickiConstant.MixedPower

#print axioms RokickiConstant.MixedPower.shiftTestLaw_proof
