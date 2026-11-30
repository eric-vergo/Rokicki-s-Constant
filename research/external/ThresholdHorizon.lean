/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.ThresholdHorizon
import research.external.GrowingThresholdDecoding

/-! # The exact finite horizon of the prime-count decoder grows with its depth -/

namespace RokickiConstant.ErdosPrimeSeries

/-- Every fixed depth eventually runs out of markers, while the exact finite horizon
eventually exceeds a square-root exponential in the depth. -/
theorem decodingHorizon_grows :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ k : ℕ in Filter.atTop,
      Real.exp (d * Real.sqrt k) < decodingHorizon k :=
  decodingHorizon_grows_of_subexponentialThresholdDecoding subexponentialThresholdDecoding_proof

end RokickiConstant.ErdosPrimeSeries

#print axioms RokickiConstant.ErdosPrimeSeries.decodingHorizon_grows
