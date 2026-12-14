/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.external.PrimeRemainder
import research.PrimeKernelLower

/-! # Unconditional lower bound for the centered prime kernel -/

namespace RokickiConstant.MarkedMoments

theorem primeKernelLowerLaw_proof : primeKernelLowerLaw :=
  primeKernelLower_of_remainder primeRemainderLaw_proof

end RokickiConstant.MarkedMoments

#print axioms RokickiConstant.MarkedMoments.primeKernelLowerLaw_proof
