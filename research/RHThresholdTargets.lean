/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.ThresholdHorizon

/-! # A prime-count input and a square-logarithmic decoding horizon -/

open Filter Real
namespace RokickiConstant.ErdosPrimeSeries

/-- The eventually valid integer-endpoint consequence of Carneiro, Milinovich and
Soundararajan, Theorem 3, under RH, specialized to interval constant three. -/
def sqrtLogIntervalCount : Prop :=
  ∀ᶠ x : ℕ in atTop, Real.sqrt x <
    ((⌊(x : ℝ) + 3 * Real.sqrt x * Real.log x⌋₊.primeCounting - x.primeCounting : ℕ) : ℝ)

/-- The normalized prime count on a real interval, with the endpoint convention of
Carneiro, Milinovich and Soundararajan, Theorem 3. -/
noncomputable def sqrtLogCountRatio (c x : ℝ) : ℝ :=
  ((⌊x + c * Real.sqrt x * Real.log x⌋₊.primeCounting - ⌊x⌋₊.primeCounting : ℕ) : ℝ) /
    Real.sqrt x

/-- Index up to which the prime-count markers are to be decoded. -/
noncomputable def sqrtLogMarker (k : ℕ) : ℕ :=
  ⌊(2 ^ k : ℝ) / (100 * Real.log (2 ^ k : ℝ) ^ 2)⌋₊

/-- All markers through the specified index decode, so the first failure lies beyond it. -/
def sqrtLogThresholdLaw : Prop :=
  ∀ᶠ k : ℕ in atTop, (∀ h ≤ sqrtLogMarker k, decodesThrough k h) ∧
    sqrtLogMarker k < decodingHorizon k

end RokickiConstant.ErdosPrimeSeries
