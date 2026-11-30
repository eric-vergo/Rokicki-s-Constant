/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.GrowingThresholdDecoding
import research.external.ThresholdPrimeBins

/-! # Uniformly growing prime-count prefixes from the unconditional prime count -/

namespace RokickiConstant.ErdosPrimeSeries

/-- The actual prime-count estimates decode all prefixes up to a square-root exponential
in the retained bit depth. -/
theorem subexponentialThresholdDecoding_proof : subexponentialThresholdDecoding :=
  subexponentialThresholdDecoding_of_bins eventually_primeCounting_dyadic_bins

end RokickiConstant.ErdosPrimeSeries

#print axioms RokickiConstant.ErdosPrimeSeries.subexponentialThresholdDecoding_proof
