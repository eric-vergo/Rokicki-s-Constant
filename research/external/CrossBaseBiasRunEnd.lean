/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseBiasRunEndCost
import research.external.CrossBaseBiasExcess

/-! # Joint precision laws on the original prime sequence -/

namespace RokickiConstant.External

/-- The optimal precision has a first-order limit, tracks the next prime-digit change
within a constant, and has both bounded and unbounded subsequences of additive excess. -/
theorem biasRunEndAndExcessLaw : CrossBase.biasRunEndAndExcessLaw :=
  CrossBase.biasRunEndAndExcessLaw_of_failure biasAdditivePrecisionFails

end RokickiConstant.External

#print axioms RokickiConstant.External.biasRunEndAndExcessLaw
