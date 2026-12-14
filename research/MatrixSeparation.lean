/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CharacterMatrixApplications
import research.MatrixSeparationTargets

/-! # Rank change needed between two embeddings -/

open scoped Matrix.Norms.Frobenius

namespace RokickiConstant

variable {I J K : Type*} [Fintype I] [Fintype J] [Field K] [CharZero K]

/-- In a normal field the comparison applies to any two complex embeddings. -/
theorem sameRankGeometry_embeddings [Normal ℚ K] (ι κ : K →ₐ[ℚ] ℂ)
    (e : J ≃ (K ≃ₐ[ℚ] K)) (β : I → K) :
    SameRankGeometry (coefficientMatrix κ e β) (coefficientMatrix ι e β) := by
  let : Algebra K ℂ := ι.toRingHom.toAlgebra
  have : IsScalarTower ℚ K ℂ := IsScalarTower.of_algebraMap_eq fun x ↦ (ι.commutes x).symm
  let E := Normal.algHomEquivAut ℚ ℂ K
  have hκ : ι.comp (E κ).toAlgHom = κ := E.symm_apply_apply κ
  have H := (coefficientMatrixLaw_proof ι e β (E κ)).2
  rwa [hκ] at H

omit [Fintype I] in
private theorem rank_add_le (U V : Matrix I J ℂ) : (U + V).rank ≤ U.rank + V.rank := by
  rw [Matrix.rank, Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

variable [DecidableEq I]

/-- Translate the approximant by the difference between the two images.
The result lies inside the unit ball about identity and has full rank. -/
theorem rankVariation_proof (A B : Matrix I I ℂ) : rankVariation A B := by
  intro C h
  have hn : ‖1 - (A - B + C)‖ < 1 := by
    rw [show 1 - (A - B + C) = (1 - A) + (B - C) by abel]
    exact (norm_add_le _ _).trans_lt h
  let : CompleteSpace (Matrix I I ℂ) := FiniteDimensional.completeSpace ℂ _
  have hu : IsUnit (A - B + C) := by
    simpa using (Units.oneSub (1 - (A - B + C)) hn).isUnit
  exact (Matrix.rank_of_isUnit _ hu).symm.le.trans (rank_add_le _ _)

/-- The two scalar values can be arbitrary, including images of an algebraic number. -/
theorem affineRankVariation_proof (R M : Matrix I I ℂ) : affineRankVariation R M := by
  intro z w C h
  have hr := rankVariation_proof _ _ C h
  rw [add_sub_add_left_eq_sub, ← sub_smul] at hr
  by_cases he : z - w = 0
  · simp only [he, zero_smul, Matrix.rank_zero, zero_add] at hr
    exact hr.trans (Nat.le_add_left _ _)
  · rwa [Matrix.rank_smul_of_mem_nonZeroDivisors M (mem_nonZeroDivisors_of_ne_zero he)] at hr

/-- A matrix of rational prefixes has the same image under arbitrary embeddings
of any characteristic-zero coefficient field. -/
theorem identitySeparation_rational (ι κ : K →ₐ[ℚ] ℂ) (P : Matrix I I ℚ) :
    identitySeparation ((P.map (algebraMap ℚ K)).map ι) ((P.map (algebraMap ℚ K)).map κ) := by
  have he (f : K →ₐ[ℚ] ℂ) : (P.map (algebraMap ℚ K)).map f = P.map (algebraMap ℚ ℂ) := by
    ext i j
    exact f.commutes (P i j)
  rw [he, he]
  exact SameRankGeometry.identitySeparation ⟨rfl, rfl, fun _ ↦ rfl⟩

end RokickiConstant

#print axioms RokickiConstant.sameRankGeometry_embeddings
#print axioms RokickiConstant.rankVariation_proof
#print axioms RokickiConstant.affineRankVariation_proof
#print axioms RokickiConstant.identitySeparation_rational
