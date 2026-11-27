/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import RokickiConstantPNT.LeastNonresidue
import RokickiConstant.General.ErdosPrimeSeries

/-! # Targets for Erdős's mean of the least quadratic nonresidue

The averaging population consists of the odd prime moduli strictly below the cutoff.
The finite sections preserve the value two, as in the definition of the Erdős prime series.
-/

open Finset Filter
open scoped Topology

namespace RokickiConstant.LeastNonresidueMeanTargets

/-- Finite mean of a real-valued statistic of the actual least nonsquare. -/
noncomputable def mean (f : ℕ → ℝ) (X : ℕ) : ℝ :=
  let primes := (range X).filter fun p ↦ p.Prime ∧ 2 < p
  (∑ p ∈ primes, f (leastNonresidue p)) / #primes

/-- Keep two in full, and the lowest k bits of every other value. -/
def sectionValue (k r : ℕ) : ℕ := if r = 2 then 2 else r % 2 ^ k

/-- The bounded section uses the unconditional fixed-rank law. -/
def sectionMean : Prop := ∀ k : ℕ,
  Tendsto (mean fun r ↦ (sectionValue k r : ℝ)) atTop (𝓝 (ErdosPrimeSeries.bitSection k))

/-- A one-sided estimate for the full mean from the distribution of its bounded sections. -/
def eventuallyLower : Prop := ∀ ε : ℝ, 0 < ε → ∀ᶠ X in atTop,
  ErdosPrimeSeries.primeSeries - ε < mean Nat.cast X

/-- Erdős's full mean formula, with all prime values including two. -/
def fullMean : Prop := Tendsto (mean Nat.cast) atTop (𝓝 ErdosPrimeSeries.primeSeries)

/-- Uniform control of the unbounded discarded part, including finite cutoffs. -/
def uniformTail : Prop := ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k ≥ K, ∀ X : ℕ,
  mean (fun r ↦ (r : ℝ) - sectionValue k r) X < ε

/-- Under the bounded-section limit, the exact remaining requirement is a uniform tail estimate. -/
def meanCriterion : Prop := sectionMean → (fullMean ↔ uniformTail)

end RokickiConstant.LeastNonresidueMeanTargets
