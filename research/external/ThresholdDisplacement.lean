/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.ThresholdDisplacement
import research.ThresholdPrimeWindow
import research.external.ThresholdThetaSaving

/-! # The unconditional secondary displacement law on the analytic pin -/

namespace RokickiConstant.External
open ErdosResidueTargets

/-- For the actual primes, proportional upwards displacement of a strictly increasing
replacement sequence determines the second term of its dyadic threshold count. -/
theorem thresholdDisplacementLaw : ErdosResidueTargets.thresholdDisplacementLaw :=
  thresholdDisplacementLaw_of_window (primeWindowLaw_of_thetaLogSaving thresholdThetaLogSaving)

end RokickiConstant.External

#print axioms RokickiConstant.External.thresholdDisplacementLaw
