/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.DeletionIdealTargets

/-! # Affine equations generate all relations for differences on the fixed schedule -/

open MvPolynomial
namespace RokickiConstant.SparseDeletion

variable {ι J : Type}

theorem affineGenerated_of_retraction {x : ι → ℝ}
    (R : MvPolynomial ι ℚ →ₐ[ℚ] MvPolynomial ι ℚ)
    (hd : ∀ i, (R (X i)).totalDegree ≤ 1) (he : ∀ i, aeval x (R (X i)) = x i)
    (hz : ∀ P, aeval x P = 0 → R P = 0) : affineGenerated x := by
  let I := Ideal.span {Q : MvPolynomial ι ℚ | Q.totalDegree ≤ 1 ∧ aeval x Q = 0}
  let π := Ideal.Quotient.mkₐ ℚ I
  have hπ : π = π.comp R := by
    ext i : 1
    apply Ideal.Quotient.eq.mpr
    refine Ideal.subset_span ⟨(totalDegree_sub _ _).trans (max_le (by simp) (hd i)), ?_⟩
    rw [map_sub, aeval_X, sub_eq_zero]
    exact (he i).symm
  intro P
  constructor
  · intro hp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change π P = 0
    rw [hπ, AlgHom.comp_apply, hz P hp, map_zero]
  · exact fun hp ↦ RingHom.mem_ker.mp
      ((show I ≤ RingHom.ker (aeval x) from Ideal.span_le.mpr fun _ h ↦ h.2) hp)

variable [Fintype ι] [Fintype J]

omit [Fintype J] in
theorem split_rows (u : ι → J → ℚ) :
    ∃ G : (J → ℚ) →ₗ[ℚ] ι → ℚ, ∀ i, Fintype.linearCombination ℚ u (G (u i)) = u i := by
  let F := Fintype.linearCombination ℚ u
  obtain ⟨g, hg⟩ := F.rangeRestrict.exists_rightInverse_of_surjective F.range_rangeRestrict
  obtain ⟨h, hh⟩ := F.range.subtype.exists_leftInverse_of_injective F.range.ker_subtype
  refine ⟨g.comp h, fun i ↦ ?_⟩
  classical
  let y := F.rangeRestrict (Pi.single i 1)
  have hy : F.range.subtype y = u i := by
    change F (Pi.single i 1) = _
    simp [F]
  have ht : h (F.range.subtype y) = y := LinearMap.congr_fun hh y
  rw [← hy, LinearMap.comp_apply, ht]
  exact congrArg F.range.subtype (LinearMap.congr_fun hg y)

theorem affineGenerated_rows {z : J → ℝ} (hz : AlgebraicIndependent ℚ z)
    {x : ι → ℝ} {r : ι → ℚ} {u : ι → J → ℚ}
    (hx : ∀ i, x i = (r i : ℝ) + Fintype.linearCombination ℚ z (u i)) :
    affineGenerated x := by
  classical
  obtain ⟨G, hG⟩ := split_rows u
  let L := Fintype.linearCombination ℚ (fun i ↦ (X i : MvPolynomial ι ℚ) - C (r i))
  let B := fun j ↦ L (G (Pi.single j 1))
  let A := Fintype.linearCombination ℚ (X : J → MvPolynomial J ℚ)
  let f := fun i ↦ C (r i) + A (u i)
  have hf : (aeval z).comp (aeval f) = aeval x := by
    ext i : 1
    simp [f, A, hx i, Fintype.linearCombination_apply]
  let R := (aeval B).comp (aeval f)
  have hr (i : ι) : R (X i) = C (r i) + L (G (u i)) := by
    have hm (j : J) (c : ℚ) : c • (Pi.single j 1 : J → ℚ) = Pi.single j c := by
      ext l
      by_cases h : l = j <;> simp [h]
    simp only [R, AlgHom.comp_apply, aeval_X, f, map_add, aeval_C, A,
      Fintype.linearCombination_apply, map_sum, map_smul, B]
    simp only [← map_smul, ← map_sum, hm, Finset.univ_sum_single, algebraMap_eq]
  apply affineGenerated_of_retraction R
  · intro i
    rw [hr]
    refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
    unfold L
    rw [Fintype.linearCombination_apply]
    refine totalDegree_finsetSum_le fun j _ ↦ (totalDegree_smul_le _ _).trans ?_
    exact (totalDegree_sub_C_le _ _).trans (by simp)
  · intro i
    have hL (v : ι → ℚ) : aeval x (L v) =
        Fintype.linearCombination ℚ z (Fintype.linearCombination ℚ u v) := by
      simp only [L, Fintype.linearCombination_apply ℚ _ v, map_sum, map_smul,
        map_sub, aeval_X, aeval_C, hx, show ∀ q : ℚ, algebraMap ℚ ℝ q = (q : ℝ) from fun _ ↦ rfl,
        add_sub_cancel_left]
    rw [hr, map_add, aeval_C, hL, hG, hx]
    simp
  · intro P hp
    rw [← hf, AlgHom.comp_apply, map_eq_zero_iff _ hz] at hp
    rw [show R P = aeval B (aeval f P) from rfl, hp, map_zero]

theorem patternIdealLaw_proof : patternIdealLaw := by
  classical
  intro ι _ a
  obtain ⟨r, hr⟩ := affine_difference a
  refine ⟨affineGenerated_rows (recurrent_independent a) (r := r) (u := patternRow a) hr,
    fun j ↦ ?_⟩
  refine affineGenerated_rows (recurrent_independent a) (r := fun i ↦ r i - r j)
    (u := fun i ↦ patternRow a i - patternRow a j) fun i ↦ ?_
  rw [show primeReading (selector (a i)) - primeReading (selector (a j)) =
    maskDiff (a i) - maskDiff (a j) by simp [maskDiff], hr, hr, map_sub, Rat.cast_sub]
  ring

end RokickiConstant.SparseDeletion
