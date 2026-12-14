/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.external.MixedSubspaceTargets
import Mathlib.Analysis.Normed.Ring.WithAbs
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # The real embedding and a pivot replacement over a finite extension -/

open NumberField Finset Module
namespace RokickiConstant.MixedPower

variable {ι : Type} [Fintype ι]

/-- All coefficients lie in a single real number field. -/
theorem coefficient_field (L : ι → ℝ) (hL : ∀ i, IsAlgebraic ℚ (L i)) :
    ∃ F : IntermediateField ℚ ℝ, NumberField F ∧ ∃ c : ι → F, ∀ j, (c j : ℝ) = L j := by
  let F := IntermediateField.adjoin ℚ (Set.range L)
  have : FiniteDimensional ℚ F := IntermediateField.finiteDimensional_adjoin (by
    rintro _ ⟨i,rfl⟩
    exact (hL i).isIntegral)
  exact ⟨F, NumberField.of_module_finite ℚ F,
    fun i ↦ ⟨L i,IntermediateField.subset_adjoin _ _ (Set.mem_range_self _)⟩,fun _ ↦ rfl⟩

variable (F : IntermediateField ℚ ℝ)

noncomputable def realPlace : AbsoluteValue F ℝ :=
  AbsoluteValue.abs.comp (algebraMap F ℝ).injective

theorem realPlace_over (v : InfinitePlace ℚ) : (realPlace F).LiesOver v.val := by
  constructor
  ext x
  change |algebraMap F ℝ (algebraMap ℚ F x)| = v x
  rw [← IsScalarTower.algebraMap_apply, Rat.infinitePlace_apply]
  simp

variable [DecidableEq ι]

noncomputable def pivotFamily (c : ι → F) (i : ι) : ι → Dual F (ι → F) :=
  Function.update LinearMap.proj i (∑ j, c j • LinearMap.proj j)

theorem pivot_independent {c : ι → F} {i : ι} (hi : c i ≠ 0)
    (h : LinearIndependent F (fun j : ι ↦ (LinearMap.proj j : Dual F (ι → F)))) :
    LinearIndependent F (pivotFamily F c i) := by
  apply h.update
  refine ⟨1, one_mem _, Finsupp.equivFunOnFinite.symm c, ?_, ?_⟩
  · simpa using (mem_nonZeroDivisors_of_ne_zero hi)
  · simp [Finsupp.linearCombination_apply, Finsupp.sum_fintype]

theorem pivot_apply {L : ι → ℝ} {c : ι → F} (hc : ∀ j, (c j : ℝ) = L j)
    (i j : ι) (x : ι → ℤ) :
    realPlace F (pivotFamily F c i j fun k ↦ algebraMap ℚ F (x k : ℚ)) =
      if j = i then |∑ k, L k * x k| else |(x j : ℝ)| := by
  change |((pivotFamily F c i j fun k ↦ algebraMap ℚ F (x k : ℚ) : F) : ℝ)| = _
  by_cases h : j = i
  · subst j
    simp [pivotFamily, LinearMap.sum_apply, hc]
  · simp [pivotFamily, h]

end RokickiConstant.MixedPower
