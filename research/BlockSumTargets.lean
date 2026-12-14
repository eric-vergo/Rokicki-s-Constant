/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.MixedPowerTargets

/-! # Additive relations among short prefixes of binary shifts -/

open Filter Real
namespace RokickiConstant.MixedPower

/-- Integer represented by `L` consecutive digits beginning at zero-based `u`. -/
noncomputable def blockValue (L u : ℕ) : ℤ :=
  (oeisA362583 (u+L) : ℤ) - 2^L * oeisA362583 u

/-- At arbitrarily large lengths two sums of words from early starts agree
to within a quarter of a word's worth of trailing bits. The largest exponent
is unique, ruling out cancellation in the denominator. -/
def earlyBlockSums : Prop :=
  ∃ C : ℕ, ∃ᶠ L : ℕ in atTop, ∃ u v w z : ℕ,
    u < v ∧ v < z ∧ w < z ∧ z ≤ C * L ∧
    |blockValue L w + blockValue L z - (blockValue L u + blockValue L v)| ≤ 2^(L/4)

/-- The early additive relation yields a symmetric mixed approximation. -/
def blockSumApproximationLaw : Prop :=
  earlyBlockSums → mixedApproximation rokickiConstant

/-- No complexity or ordinary repetition condition is required. -/
def blockSumTestLaw : Prop :=
  earlyBlockSums → Transcendental ℚ rokickiConstant

end RokickiConstant.MixedPower
