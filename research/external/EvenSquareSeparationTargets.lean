/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.external.EvenSquareMeasurable
import research.external.EvenSquareRelations
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! # Arithmetic separation between individual prime limits and their limiting law -/

open MeasureTheory Filter Topology Polynomial
namespace RokickiConstant.EvenSquares

/-- The field obtained by adjoining the prime-digit constant to the rationals. -/
noncomputable def primeFieldExtension : IntermediateField ℚ ℝ :=
  IntermediateField.adjoin ℚ {Real.rokickiConstant}

/-- Every set with null boundary has its predicted frequency among the even exponents. -/
def boundaryLaw : Prop :=
  ∀ S : Set ℝ, biasMeasure (frontier S) = 0 →
    Tendsto (proportion fun m ↦ classMass (2 * m) ∈ S) atTop (𝓝 (biasMeasure.real S))

/-- Every fixed finite collection of nonzero polynomial tests over the common field
fails to vanish for a density-one set of even exponents. Almost every draw from
the limiting law escapes every nonzero polynomial over that field at once. -/
def separationLaw : Prop :=
  (∀ b : ℕ, 2 ≤ b → classMass b ∈ primeFieldExtension) ∧
  (∀ᵐ x ∂biasMeasure, Transcendental primeFieldExtension x) ∧
  (∀ S : Finset (Polynomial primeFieldExtension),
    Tendsto (proportion fun m ↦ ∃ p ∈ S, p ≠ 0 ∧ aeval (classMass (2 * m)) p = 0)
      atTop (𝓝 0)) ∧
  (∀ a : ℝ, Tendsto (proportion fun m ↦ classMass (2 * m) = a) atTop (𝓝 0))

end RokickiConstant.EvenSquares
