/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.SmoothPackingTargets
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-! # Metric size of exceptional approximation sets -/

open Filter
namespace RokickiConstant.MixedPower

/-- The finite-prime residual test, allowing unreduced fractions. -/
def residualSet (S : Finset ℕ) (η : ℝ) : Set ℝ :=
  {x | ∃ᶠ D : ℕ in atTop, ∃ a : ℕ, 0 < a ∧ a ≤ D ∧
    smoothResidual S x a D ≤ 1 / (D : ℝ) ^ η}

/-- The ordinary approximation test with a large part supported on S. -/
def valuationSet (S : Finset ℕ) (ε : ℝ) : Set ℝ :=
  {x | ∃ᶠ D : ℕ in atTop, ∃ a : ℕ, 0 < a ∧ a ≤ D ∧
    |x - a / (D : ℝ)| ≤ 1 / (D : ℝ) ^ 2 ∧
    (D : ℝ) ^ ε ≤ (smoothPart S a : ℝ) * smoothPart S D}

/-- Both bounds concern each fixed finite prime set and each fixed saving. -/
def smoothMetricLaw : Prop :=
  ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → ∀ η : ℝ, 0 < η →
    dimH (residualSet S η) ≤ ENNReal.ofReal (2 / (2 + η)) ∧
    dimH (valuationSet S η) ≤ ENNReal.ofReal (1 - η / 2)

end RokickiConstant.MixedPower
