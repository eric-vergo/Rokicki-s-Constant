/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import research.DeletionIndependenceTargets

/-! # One possible exception among translated independent values -/

namespace RokickiConstant.SparseDeletion

/-- After omitting either the common baseline or one other reading, the
remaining readings are algebraically independent. -/
def translatedLaw : Prop :=
  ∀ {ι : Type} (b : ℝ) (y : ι → ℝ), AlgebraicIndependent ℚ (fun i ↦ y i - b) →
    AlgebraicIndependent ℚ y ∨ ∃ i : ι,
      AlgebraicIndependent ℚ (fun o : Option {j : ι // j ≠ i} ↦ o.elim b (fun j ↦ y j.val))

end RokickiConstant.SparseDeletion
