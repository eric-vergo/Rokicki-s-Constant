/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.CarryOrder
import research.external.ProportionalGrid

/-! # The prime-specific bound on the cleared multiplier -/

namespace RokickiConstant.MixedPower

theorem affineOrderLaw_proof : affineOrderLaw :=
  affineOrder_of_grid Stammer.proportionalGridLaw_proof

end RokickiConstant.MixedPower

#print axioms RokickiConstant.MixedPower.affineOrderLaw_proof
