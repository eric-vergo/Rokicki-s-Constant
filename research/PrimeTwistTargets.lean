/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PrimitiveMeanTargets
import Mathlib.NumberTheory.DirichletCharacter.Bounds

/-! # A mean over ordinary prime twists on one common interval -/

open Finset Real
namespace RokickiConstant.MarkedMoments

/-- Explicit half-open physical support. -/
noncomputable def primeTwist (X Z : ℕ) {d : ℕ} (χ : DirichletCharacter ℂ d) : ℂ :=
  ∑ p ∈ Ico X Z with p.Prime, χ p

/-- Removing prime powers and logarithmic weights costs at most a
square-root remainder per character. -/
def primeTwistLaw : Prop :=
  ∀ (X Z d : ℕ) (χ : DirichletCharacter ℂ d) (E : ℝ), 3 ≤ X → X ≤ Z →
    (∀ y ∈ Icc 2 Z, ‖mangoldtTwist χ y‖ ≤ E) →
    ‖primeTwist X Z χ‖ ≤ (2 * E + 2 * sqrt Z * log Z) / log X

/-- The estimate is uniform in the lower endpoint X. -/
def primeTwistMeanLaw : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ X Z Q : ℕ, 3 ≤ X → X ≤ Z → 4 ≤ Z → (Q : ℝ) ≤ sqrt Z →
    ∑ d ∈ Icc 1 Q, primitiveMass (fun _ χ ↦ ‖primeTwist X Z χ‖) d ≤
      (2 * (C * primitiveScale Z Q) + 2 * sqrt Z * log Z * (Q : ℝ)^2) / log X

end RokickiConstant.MarkedMoments
