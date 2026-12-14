/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.MixedPowerTargets
import Mathlib.NumberTheory.Height.NumberField

/-! # Specializing the Subspace Theorem to a single algebraic form -/

open NumberField Finset Real
namespace RokickiConstant.MixedPower

/-- One fixed set of places pays for all factors of S on every integer. -/
def stripPlacesLaw : Prop :=
  ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → ∃ V : Finset (FinitePlace ℚ),
    ∀ a : ℤ, a ≠ 0 → |(a : ℝ)| * ∏ v ∈ V, v (a : ℚ) ≤ outside S a

/-- The rational subspace conclusion in dimensions at least two. -/
def pivotCoverLaw : Prop :=
  ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → ∀ (s : Finset ℕ), 2 ≤ s.card →
    ∀ (i : ℕ), i ∈ s → ∀ L : ℕ → ℝ, (∀ j ∈ s, IsAlgebraic ℚ (L j)) → L i ≠ 0 →
    ∀ η : ℝ, 0 < η → η < 1 → ∃ T : Finset (Submodule ℚ (s → ℚ)),
      (∀ W ∈ T, W ≠ ⊤) ∧ ∀ x : ℕ → ℤ, (∀ j ∈ s, x j ≠ 0) →
      (∀ j ∈ s, |(x j : ℝ)| ≤ |(x i : ℝ)|) →
      |∑ j ∈ s, L j * x j| * (∏ j ∈ s, (outside S (x j) : ℝ)) ≤
        |(x i : ℝ)| ^ (1-η) → ∃ W ∈ T, (fun j : s ↦ (x j : ℚ)) ∈ W

/-- The only premise for the original value is the occurrence of approximations. -/
def mixedOccurrenceLaw : Prop :=
  mixedApproximation rokickiConstant → Transcendental ℚ rokickiConstant

end RokickiConstant.MixedPower
