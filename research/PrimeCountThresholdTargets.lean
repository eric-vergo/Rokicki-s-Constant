/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import RokickiConstant.General.CoordinateSize

/-! # Prime-count expressions for bit sections of the prime series -/

namespace RokickiConstant.ErdosPrimeSeries

/-- The mass beyond the positive threshold `(m+1)2^k`. -/
noncomputable def thresholdMass (k m : ℕ) : ℝ :=
  1 / 2 ^ ((m + 1) * 2 ^ k).primeCounting

/-- The omitted prime mass is the sum over all positive thresholds. -/
def PositiveThresholdIdentity : Prop := ∀ k, 1 ≤ k →
  primeSeries - bitSection k = 2 ^ k * ∑' m, thresholdMass k m

/-- The bit coordinate is twice the alternating sum over the same thresholds. -/
def AlternatingThresholdIdentity : Prop := ∀ k, 1 ≤ k →
  Real.primeBitCoordinate k = 2 * ∑' m, (-1 : ℝ) ^ m * thresholdMass k m

end RokickiConstant.ErdosPrimeSeries
