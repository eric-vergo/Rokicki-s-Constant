/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.GapIntensityTargets
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

/-! # An adaptive one-sided correlation at logarithmic shifts -/

open Finset Filter Real Topology
namespace RokickiConstant.GapCarry
open ArithmeticFunction (vonMangoldt)
open ErdosPrimeSeries

/-- The weight is determined at the starting prime before looking forward. -/
noncomputable def adaptiveCorrelation (b N L k : ℕ) : ℝ :=
  ∑ i ∈ Ico N (2*N), intensityWeight b i L k (log N) *
    ∑ h ∈ Icc 1 ⌊intensityScale k * log N⌋₊, (vonMangoldt (allPrime (i+L)+h) - 1)

/-- A single upper bound. The allowable bias is positive for δ smaller than 2⁻ᵏ. -/
def adaptiveEstimate : Prop :=
  ∀ b : ℕ, 0 < b → ∃ᶠ k : ℕ in atTop, ∃ (L : ℕ → ℕ) (δ : ℝ), 0 < δ ∧
    Tendsto (fun N ↦ (L N : ℝ) / N) atTop (𝓝 0) ∧
    Tendsto (fun N : ℕ ↦ log N / 2^L N) atTop (𝓝 0) ∧
    ∀ ε : ℝ, 0 < ε → ∃ᶠ N : ℕ in atTop,
      adaptiveCorrelation b N (L N) k ≤
        ((1/2^k - δ)*weightMass b N (L N) k (log N) + ε*N)*log N

/-- No further prime distribution hypothesis is required. -/
def adaptiveCriterion : Prop := adaptiveEstimate → Irrational primeSeries

end RokickiConstant.GapCarry
