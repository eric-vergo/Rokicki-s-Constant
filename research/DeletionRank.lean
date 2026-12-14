/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.DeletionRow
import Mathlib.LinearAlgebra.Dimension.Free

/-! # Computing the transcendence degree by ordinary row reduction -/

namespace RokickiConstant.SparseDeletion

variable {ι J : Type} [Fintype J]

theorem adjoin_rows_le {z : J → ℝ} {x : ι → ℝ} {r : ι → ℚ} {u : ι → J → ℚ}
    (hx : ∀ i, x i = (r i : ℝ) + Fintype.linearCombination ℚ z (u i))
    (S : Subalgebra ℚ ℝ) :
    Algebra.adjoin ℚ (Set.range x) ≤ S ↔ Submodule.span ℚ (Set.range u) ≤
      S.toSubmodule.comap (Fintype.linearCombination ℚ z) := by
  rw [Algebra.adjoin_le_iff, Submodule.span_le, Set.range_subset_iff, Set.range_subset_iff]
  refine forall_congr' fun i ↦ ?_
  change x i ∈ S ↔ Fintype.linearCombination ℚ z (u i) ∈ S
  rw [hx]
  have h : (r i : ℝ) ∈ S := S.algebraMap_mem (r i)
  exact ⟨fun he ↦ by simpa using S.sub_mem he h, S.add_mem h⟩

theorem affine_rank {z : J → ℝ} (hz : AlgebraicIndependent ℚ z)
    {x : ι → ℝ} {r : ι → ℚ} {u : ι → J → ℚ}
    (hx : ∀ i, x i = (r i : ℝ) + Fintype.linearCombination ℚ z (u i)) :
    Algebra.trdeg ℚ (Algebra.adjoin ℚ (Set.range x)) =
      Module.finrank ℚ (Submodule.span ℚ (Set.range u)) := by
  let V := Submodule.span ℚ (Set.range u)
  let b := Module.finBasis ℚ V
  let y := V.subtype ∘ b
  have hs : V = Submodule.span ℚ (Set.range y) := by
    unfold y
    rw [Set.range_comp, Submodule.span_image, b.span_eq, Submodule.map_subtype_top]
  have h := independent_rows hz (b.linearIndependent.map' V.subtype V.ker_subtype)
  have he : Algebra.adjoin ℚ (Set.range x) =
      Algebra.adjoin ℚ (Set.range (Fintype.linearCombination ℚ z ∘ y)) := by
    apply eq_of_forall_ge_iff
    intro S
    rw [adjoin_rows_le hx, adjoin_rows_le (r := fun _ ↦ 0) (u := y) (z := z)
      (by simp)]
    exact congrArg (fun W ↦ W ≤ S.toSubmodule.comap (Fintype.linearCombination ℚ z)) hs |>.to_iff
  rw [he, ← h.aevalEquiv.trdeg_eq, MvPolynomial.trdeg_of_isDomain]
  simp [V]

open Classical in
theorem affine_difference [Fintype ι] (a : ι → ℕ → Prop) :
    ∃ r : ι → ℚ, ∀ i, maskDiff (a i) = (r i : ℝ) +
      Fintype.linearCombination ℚ (maskDiff ∘ patternMask a) (patternRow a i) := by
  obtain ⟨r, _, _, hr⟩ := transient_offset a
  refine ⟨r, fun i ↦ ?_⟩
  rw [hr, Fintype.linearCombination_apply]
  congr 1
  exact Finset.sum_congr rfl fun v _ ↦ by cases h : v.val i <;> simp [patternRow, h]

theorem patternRankLaw_proof : patternRankLaw := by
  classical
  intro ι _ a
  obtain ⟨r, hr⟩ := affine_difference a
  exact affine_rank (recurrent_independent a) (r := r) hr

theorem relativeRankLaw_proof : relativeRankLaw := by
  classical
  intro ι _ a j
  obtain ⟨r, hr⟩ := affine_difference a
  refine affine_rank (recurrent_independent a) (r := fun i ↦ r i - r j) fun i ↦ ?_
  rw [show primeReading (selector (a i)) - primeReading (selector (a j)) =
    maskDiff (a i) - maskDiff (a j) by simp [maskDiff], hr, hr, map_sub, Rat.cast_sub]
  ring

end RokickiConstant.SparseDeletion
