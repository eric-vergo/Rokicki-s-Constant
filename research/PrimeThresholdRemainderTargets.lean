/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PrimeCountThresholdTargets

/-! # Relative remainders at fixed prime-count thresholds -/

open Filter Topology

namespace RokickiConstant.ErdosPrimeSeries

/-- At each fixed positive threshold the entire remaining mass is asymptotic to
the first term. The zero-based index `h` denotes the threshold `(h + 1) * 2 ^ k`. -/
def PositiveThresholdRemainders : Prop := ∀ h : ℕ,
  Tendsto (fun k ↦ (∑' n, thresholdMass k (h + n)) / thresholdMass k h) atTop (𝓝 1)

/-- The alternating remainder, oriented with a positive first term, has the same
relative asymptotic at each fixed threshold. -/
def AlternatingThresholdRemainders : Prop := ∀ h : ℕ,
  Tendsto (fun k ↦ (∑' n, (-1 : ℝ) ^ n * thresholdMass k (h + n)) /
    thresholdMass k h) atTop (𝓝 1)

end RokickiConstant.ErdosPrimeSeries
