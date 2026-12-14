/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.external.QuarterFamily
import research.PrimeRemainder

/-! # Unconditional bound on the nonprincipal character contribution -/

namespace RokickiConstant.MarkedMoments

theorem primeRemainderLaw_proof : primeRemainderLaw :=
  primeRemainder_of_quarterFamily quarterFamilyLaw_proof

end RokickiConstant.MarkedMoments

#print axioms RokickiConstant.MarkedMoments.primeRemainderLaw_proof
