/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.external.EvenSquareTargets

/-! # How often do even radices give a downward bias? -/

open Filter Finset Topology
namespace RokickiConstant.EvenSquares

/-- Twice the product of the first n odd primes. -/
noncomputable def modulus (n : ℕ) : ℕ := 2 * ∏ i ∈ range n, oddPrime i

/-- Contribution of the first n candidates for the least missing odd prime. -/
noncomputable def partialFrequency (n : ℕ) : ℝ :=
  ∑ i ∈ range n, if oddPrime i % 4 = 1 then
    (modulus i : ℝ)⁻¹ - (modulus (i + 1) : ℝ)⁻¹ else 0

/-- Count even radices from two through twice X using the limiting probability
for each fixed radix. -/
noncomputable def belowCount (X : ℕ) : ℕ := by
  classical
  exact #{i ∈ range X | classMass (2 * (i + 1)) < 1 / 2}

/-- The prime limit is taken separately for each radix before averaging over radices. -/
def frequencyLaw : Prop :=
  ∃ δ : ℝ, Tendsto (fun X : ℕ ↦ (belowCount X : ℝ) / X) atTop (𝓝 δ) ∧
    Tendsto partialFrequency atTop (𝓝 δ) ∧ Irrational δ ∧
    ∀ n, 0 < δ - partialFrequency n ∧ δ - partialFrequency n < (modulus n : ℝ)⁻¹

end RokickiConstant.EvenSquares
