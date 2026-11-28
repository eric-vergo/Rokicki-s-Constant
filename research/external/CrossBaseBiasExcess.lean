/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseBiasLongRuns
import research.external.PrimeDigitInputs

/-! # Unbounded decoding overhead for the actual odd-prime sequence -/

namespace RokickiConstant.External

/-- On the actual prime sequence, arbitrarily late depth-N decoding problems defeat
every fixed budget of N plus a constant number of bits. -/
theorem biasAdditivePrecisionFails : CrossBase.biasAdditivePrecisionFails :=
  CrossBase.biasAdditivePrecisionFails_of_zero_runs rokickiDigit_mean_and_zero_runs.2

/-- A fixed seed gives asymptotically one precision bit per prime digit, while the
additive overhead exceeds every fixed constant arbitrarily late. -/
theorem biasUnboundedExcessLaw : CrossBase.biasUnboundedExcessLaw :=
  CrossBase.biasUnboundedExcessLaw_of_failure biasAdditivePrecisionFails

end RokickiConstant.External

#print axioms RokickiConstant.External.biasAdditivePrecisionFails
#print axioms RokickiConstant.External.biasUnboundedExcessLaw
