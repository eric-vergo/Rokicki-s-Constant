/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.MixedPowerTargets

/-! # Binary and ternary shifts of the same real number -/

open Filter
namespace RokickiConstant.MixedPower

/-- With a fixed exponent, the distance of the two shifts modulo one is
small for arbitrarily large absolute differences of the multipliers. -/
def mixedReturns (x : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ D : ℕ in atTop, ∃ n m : ℕ, 0 < n ∧ 0 < m ∧
    D = ((2:ℤ)^n - 3^m).natAbs ∧ ∃ a : ℤ, |D*x - a| ≤ 1 / (D:ℝ)^δ

/-- The signed difference and nearest integer give three coordinates on {2,3}. -/
def mixedReturnLaw : Prop :=
  ∀ x : ℝ, x ≠ 0 → mixedReturns x → mixedApproximation x

end RokickiConstant.MixedPower
