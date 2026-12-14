/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.external.EvenSquareCells
import research.SparseSampleTargets
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # The probability law on class-three densities over even exponents -/

open MeasureTheory Filter Topology Finset
namespace RokickiConstant.EvenSquares

/-- Weak convergence of the limiting class-three probabilities over even exponents.
Both empirical and limiting laws are carried by the unit interval. -/
def weakLimit (μ : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ μ (Set.Icc 0 1) = 1 ∧
  ∀ f : ℝ → ℝ, Continuous f →
    Tendsto (fun X : ℕ ↦ (∑ i ∈ range X, f (classMass (2 * (i + 1)))) / X)
      atTop (𝓝 (∫ x, f x ∂μ))

/-- The limiting law has no atoms, has full interval support, and is concentrated
on a measurable set of Hausdorff dimension zero. -/
def distributionLaw : Prop :=
  ∃ μ : Measure ℝ, weakLimit μ ∧ NullSingletonClass μ ∧
    (∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → 0 < μ (Set.Ioo a b)) ∧
    (∃ S : Set ℝ, MeasurableSet S ∧ μ S = 1 ∧ dimH S = 0) ∧
    ∀ᵐ x ∂μ, SparseDeletion.primeSample x ∧ Transcendental ℚ x ∧
      (x.IsNormal 2 ↔ Real.rokickiConstant.IsNormal 2)

end RokickiConstant.EvenSquares
