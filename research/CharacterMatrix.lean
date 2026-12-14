/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CharacterMatrixTargets

/-! # Archimedean rank approximations of full coefficient orbits -/

open scoped Matrix Matrix.Norms.Frobenius

namespace RokickiConstant

variable {I J K : Type*} [Field K] [CharZero K] [Fintype I] [Fintype J]

private theorem rankErrors_subset (A : Matrix I J ℂ) (p : Equiv.Perm J) (r : ℕ) :
    rankErrors A r ⊆ rankErrors (A.submatrix id p) r := by
  rintro _ ⟨B, hB, rfl⟩
  refine ⟨B.submatrix id p, (B.rank_submatrix (Equiv.refl I) p).le.trans hB, ?_⟩
  rw [Matrix.frobenius_norm_def, Matrix.frobenius_norm_def]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact Equiv.sum_comp p fun j ↦ ‖(A - B) i j‖ ^ (2 : ℝ)

/-- Column permutations act isometrically on approximants of every bounded rank. -/
theorem sameRankGeometry_submatrix (A : Matrix I J ℂ) (p : Equiv.Perm J) :
    SameRankGeometry (A.submatrix id p) A := by
  refine ⟨?_, A.rank_submatrix (Equiv.refl I) p, fun r ↦ ?_⟩
  · rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]
  · refine Set.Subset.antisymm ?_ (rankErrors_subset A p r)
    have he : (A.submatrix id p).submatrix id p.symm = A := by
      ext i j
      simp
    simpa only [he] using rankErrors_subset (A.submatrix id p) p.symm r

/-- Left composition by a field automorphism is a permutation of the full column set. -/
theorem coefficientMatrixLaw_proof (ι : K →ₐ[ℚ] ℂ) (e : J ≃ (K ≃ₐ[ℚ] K)) (β : I → K) :
    coefficientMatrixLaw ι e β := by
  intro τ A B
  let p := (e.trans (Equiv.mulLeft τ)).trans e.symm
  have hp : B = A.submatrix id p := by
    ext i j
    change ι (τ (e j (β i))) = ι (e (e.symm (τ * e j)) (β i))
    rw [e.apply_symm_apply]
    rfl
  exact ⟨⟨p, hp⟩, hp.symm ▸ sameRankGeometry_submatrix A p⟩

end RokickiConstant

#print axioms RokickiConstant.coefficientMatrixLaw_proof
