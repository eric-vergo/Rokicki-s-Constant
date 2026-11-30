/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.UniformThresholdDecoding

/-! # Uniform decoding at subexponential and power scales -/

open Filter Real
namespace RokickiConstant.ErdosPrimeSeries

/-- Every initial segment of up to exp(d sqrt k) threshold positions can be read
simultaneously from the exact normalized residue-plane tail. -/
def subexponentialThresholdDecoding : Prop :=
  ∃ d : ℝ, 0 < d ∧ ∀ᶠ k : ℕ in atTop, ∀ h : ℕ,
    (h : ℝ) ≤ exp (d * sqrt k) → decodesThrough k h

/-- A prime in every sufficiently late leftward interval of power length. -/
def primeInPowerWindow (θ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop, ∃ p : ℕ, p.Prime ∧ p ≤ x ∧
    (x : ℝ) - C * (x : ℝ) ^ θ ≤ p

/-- Every h no larger than the given power of 2^k decodes simultaneously. -/
def powerThresholdDecoding (α : ℝ) : Prop := ∀ᶠ k : ℕ in atTop, ∀ h : ℕ,
  (h : ℝ) ≤ (2 ^ k : ℝ) ^ α → decodesThrough k h

end RokickiConstant.ErdosPrimeSeries
