/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.WideOrderTargets

/-! # Two-sided two-adic residual of an arbitrary rational presentation -/

open Filter
namespace RokickiConstant.MixedPower

/-- The denominator weight is its odd part. Remove the two-part of the numerator. -/
noncomputable def weightedResidual (x : ℝ) (D : ℕ) (a : ℤ) : ℝ :=
  |D * x - a| * ((ordCompl[2] D : ℕ) : ℝ) / 2 ^ (a.natAbs.factorization 2)

/-- Common dyadic scaling is neutral, and every other common multiplier costs
its odd part squared. -/
def weightedScaleLaw : Prop :=
  ∀ (x : ℝ) (g D : ℕ) (a : ℤ), 0 < g → a ≠ 0 →
    weightedResidual x (g * D) (g * a) = ((ordCompl[2] g : ℕ) : ℝ) ^ 2 * weightedResidual x D a

/-- Unreduced two-sided bound for algebraic irrational numbers. -/
def weightedLowerLaw : Prop :=
  ∀ x : ℝ, Irrational x → IsAlgebraic ℚ x → ∀ η : ℝ, 0 < η →
    ∀ᶠ D : ℕ in atTop, ∀ a : ℤ, 1 ≤ a → a ≤ D →
      1 / (D : ℝ) ^ η < weightedResidual x D a

end RokickiConstant.MixedPower
