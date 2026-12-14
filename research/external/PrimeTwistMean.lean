/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.external.PrimitiveMean
import research.PrimeTwistMean

/-! # Unconditional primitive mean over an interval of primes -/

namespace RokickiConstant.MarkedMoments

theorem primeTwistMeanLaw_proof : primeTwistMeanLaw :=
  primeTwistMean_of_primitive primitiveMeanLaw_proof

end RokickiConstant.MarkedMoments

#print axioms RokickiConstant.MarkedMoments.primeTwistMeanLaw_proof
