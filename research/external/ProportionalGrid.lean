/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.ProportionalGrid
import research.external.PrimeKernelLower

/-! # Unconditional digit and grid separation on proportional intervals -/

namespace RokickiConstant.Stammer

theorem proportionalDigitLaw_proof : proportionalDigitLaw :=
  proportionalDigit_of_kernel MarkedMoments.primeKernelLowerLaw_proof

theorem proportionalGridLaw_proof : proportionalGridLaw :=
  proportionalGrid_of_digit proportionalDigitLaw_proof

end RokickiConstant.Stammer

#print axioms RokickiConstant.Stammer.proportionalDigitLaw_proof
#print axioms RokickiConstant.Stammer.proportionalGridLaw_proof
