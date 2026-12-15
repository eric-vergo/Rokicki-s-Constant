/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeXorKernelTargets

/-! # Uniform prefix control for short-range triangular arrays -/

open Finset Filter Topology MeasureTheory
namespace RokickiConstant.PrimeXor.Grid

/-- Within a dyadic sample range, round the number of starts down to this mesh. -/
def mesh (L : ℕ) := 2^L / L^2 + 1

/-- Every row has size O(L) and is uncorrelated with rows more than 8L indices away.
The sample size enters each row only through its bit length. -/
def rowLaw : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ],
    ∀ (Y : ℕ → ℕ → Ω → ℝ) (A : ℝ), 0 ≤ A →
    (∀ L n, Measurable (Y L n)) →
    (∀ L n ω, |Y L n ω| ≤ A * L) →
    (∀ L m n, m + 8*L < n → ∫ ω, Y L m ω * Y L n ω ∂μ = 0) →
    ∀ᵐ ω ∂μ, Tendsto (fun N : ℕ ↦ (∑ n ∈ range N, Y (depth N) n ω) / N) atTop (𝓝 0)

end RokickiConstant.PrimeXor.Grid
