/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PowerExcursion
import research.external.PrimeKernelLower

/-! # The centered prime race at power widths -/

namespace RokickiConstant.MarkedMoments

theorem powerExcursionLaw_proof : powerExcursionLaw :=
  powerExcursion_of_kernel primeKernelLowerLaw_proof

end RokickiConstant.MarkedMoments

#print axioms RokickiConstant.MarkedMoments.powerExcursionLaw_proof
