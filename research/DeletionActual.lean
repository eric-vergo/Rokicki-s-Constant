/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.DeletionActualTargets

/-! # Adjoining the common baseline away from the Mahler exception -/

open Real
namespace RokickiConstant.SparseDeletion

theorem baseline_transcendental
    (h : ¬ (Transcendental ℚ rokickiConstant ∧ unboundedExponent rokickiConstant)) :
    Transcendental maskField (primeReading baseline) := by
  intro ha
  have hd := minpoly.natDegree_pos ha.isIntegral
  have he := maskFieldCriterion_proof _ (minpoly.ne_zero ha.isIntegral)
    (minpoly.aeval maskField (primeReading baseline))
  exact h ⟨he.1, _, hd, he.2⟩

theorem actualMaskLaw_proof : actualMaskLaw := by
  classical
  intro h ι _ a
  let z := maskDiff ∘ patternMask a
  let t := fun j : Option {v // recurrent a v} ↦ j.elim (primeReading baseline) z
  have ht : AlgebraicIndependent ℚ t := by
    apply ((recurrent_independent a).option_iff_transcendental _).mpr
    refine Transcendental.of_tower_top_of_subalgebra_le (B := maskField.toSubalgebra)
      (Algebra.adjoin_le ?_) (baseline_transcendental h)
    rintro _ ⟨v, rfl⟩
    exact IntermediateField.subset_adjoin ℚ _ ⟨patternMask a v, rfl⟩
  obtain ⟨r, hr⟩ := affine_difference a
  have hx (i) : primeReading (selector (a i)) = (r i : ℝ) +
      Fintype.linearCombination ℚ t (augmentedRow a i) := by
    have he := hr i
    rw [maskDiff, Fintype.linearCombination_apply] at he
    rw [Fintype.linearCombination_apply, Fintype.sum_option]
    simp only [t, z, augmentedRow, Option.elim_none, Option.elim_some, one_smul]
    linarith
  exact ⟨affineGenerated_rows ht hx, affine_rank ht hx⟩

end RokickiConstant.SparseDeletion
