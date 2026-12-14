/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.GapMeanScale

/-! # A single weighted prime count after a finite residue test -/

open Finset Filter Real Topology
namespace RokickiConstant.GapCarry
open ErdosTailOrbit ErdosPrimeSeries

/-- A threshold tending to one, strictly below the rationality cost. -/
noncomputable def intensityScale (k : ℕ) : ℝ := 1 - 2 / 2^k

/-- Discount large positive residues. The argument uses only the previous L gaps. -/
noncomputable def intensityWeight (b i L k : ℕ) (x : ℝ) : ℝ :=
  max (intensityScale k - (carryResidue b i L : ℝ) / b / x) 0 ^ k

/-- Count primes in (p_n, p_n + a] including the upper endpoint. -/
noncomputable def futureCount (n : ℕ) (a : ℝ) : ℕ :=
  ((Icc 1 ⌊a⌋₊).filter fun d ↦ (Nat.nth Nat.Prime n + d).Prime).card

noncomputable def weightMass (b N L k : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Ico N (2*N), intensityWeight b i L k x

noncomputable def weightedCount (b N L k : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Ico N (2*N), intensityWeight b i L k x * futureCount (i+L) (intensityScale k*x)

/-- Positive lower mean deviation from a rigid spacing, with individual losses capped at one. -/
def gapDeviation : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∀ᶠ N : ℕ in atTop, η*N ≤
    ∑ i ∈ Ico N (2*N), min 1 |(blockNumerator i 1 : ℝ) / log N - 1|

/-- A finite inequality including the terminal boundary and every possible large carry. -/
def intensityLaw : Prop :=
  ∀ q : ℚ, (q : ℝ) = primeSeries → ∀ N L k : ℕ, 2 ≤ k → ∀ x : ℝ, 0 < x →
    (1 - 1 / 2^k) * weightMass q.den N L k x ≤ weightedCount q.den N L k x +
      1 + q.den * (primeTail (2*N+L) - primeTail (N+L)) / 2^L

/-- A fixed high enough power forces positive weight under rationality. -/
def weightMassLaw : Prop :=
  gapDeviation → ∀ q : ℚ, (q : ℝ) = primeSeries → ∀ᶠ k : ℕ in atTop,
    ∀ L : ℕ → ℕ, Tendsto (fun N ↦ (L N : ℝ) / N) atTop (𝓝 0) →
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ N : ℕ in atTop, η*N ≤ weightMass q.den N (L N) k (log N)

/-- It is enough that every fixed b has this one-sided estimate at arbitrarily
large fixed powers. No lower bound on the mass is part of the hypothesis. -/
def intensityCriterion : Prop :=
  gapDeviation →
  (∀ b : ℕ, 0 < b → ∃ᶠ k : ℕ in atTop, ∃ (L : ℕ → ℕ) (δ : ℝ), 0 < δ ∧
    Tendsto (fun N ↦ (L N : ℝ) / N) atTop (𝓝 0) ∧
    Tendsto (fun N : ℕ ↦ log N / 2^L N) atTop (𝓝 0) ∧
    ∀ ε : ℝ, 0 < ε → ∃ᶠ N : ℕ in atTop,
      weightedCount b N (L N) k (log N) ≤
        (1 - 1 / 2^k - δ)*weightMass b N (L N) k (log N) + ε*N) →
      Irrational primeSeries

end RokickiConstant.GapCarry
