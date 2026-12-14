/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.external.EvenSquareBoundary

/-! # Algebraic separation from the field of the individual limits -/

open MeasureTheory Filter Topology Polynomial
namespace RokickiConstant.EvenSquares

theorem common_field_countable : Countable primeFieldExtension := by
  let _ : Countable ℚ[X] :=
    Cardinal.mk_le_aleph0_iff.mp (Polynomial.cardinalMk_le_max.trans (by simp))
  let f (u : ℚ[X] × ℚ[X]) := aeval Real.rokickiConstant u.1 / aeval Real.rokickiConstant u.2
  suffices (primeFieldExtension : Set ℝ) ⊆ Set.range f from
    ((Set.countable_range f).mono this).to_subtype
  intro x hx
  obtain ⟨p, q, he⟩ := (IntermediateField.mem_adjoin_simple_iff ℚ x).mp hx
  exact ⟨(p, q), he.symm⟩

theorem mass_mem_common_field {b : ℕ} (hb : 2 ≤ b) :
    classMass b ∈ primeFieldExtension := by
  rw [mass_eq_correction hb]
  have h : (2 : ℝ) ∈ primeFieldExtension := by simp
  have ha : (correction b : ℝ) ∈ primeFieldExtension := by simp
  exact primeFieldExtension.add_mem (primeFieldExtension.mul_mem
    (pow_mem h (deletions b)) (IntermediateField.mem_adjoin_simple_self ℚ _)) ha

/-- The ambient field varies outside the almost-everywhere quantifier. -/
theorem ae_transcendental_over (K : IntermediateField ℚ ℝ) [Countable K] :
    ∀ᵐ x ∂biasMeasure, Transcendental K x := by
  let _ := biasMeasure_noAtoms
  exact (Algebraic.countable K ℝ).ae_notMem biasMeasure

/-- Finite tests may use arbitrary real coefficients. Zero polynomials are ignored. -/
theorem finite_tests (K : IntermediateField ℚ ℝ) (S : Finset (Polynomial K)) :
    Tendsto (proportion fun m ↦ ∃ p ∈ S, p ≠ 0 ∧ aeval (classMass (2 * m)) p = 0)
      atTop (𝓝 0) := by
  have hf : (⋃ p ∈ S, p.rootSet ℝ).Finite :=
    S.finite_toSet.biUnion fun p _ ↦ p.rootSet_finite ℝ
  simpa only [Set.mem_iUnion, mem_rootSet, exists_prop] using finite_frequency hf

theorem separationLaw_proof : separationLaw := by
  let _ := common_field_countable
  refine ⟨fun _ ↦ mass_mem_common_field, ae_transcendental_over primeFieldExtension,
    finite_tests primeFieldExtension, ?_⟩
  intro a
  simpa only [Set.mem_singleton_iff] using finite_frequency (Set.finite_singleton a)

end RokickiConstant.EvenSquares
