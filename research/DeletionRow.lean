/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.DeletionRankTargets
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Independent linear forms in algebraically independent values -/

open MvPolynomial
namespace RokickiConstant.SparseDeletion

variable {ι J : Type} [Fintype ι] [Fintype J]

theorem independent_rows {z : J → ℝ} (hz : AlgebraicIndependent ℚ z)
    {u : ι → J → ℚ} (hu : LinearIndependent ℚ u) :
    AlgebraicIndependent ℚ (Fintype.linearCombination ℚ z ∘ u) := by
  classical
  let F := Fintype.linearCombination ℚ u
  obtain ⟨g, hg⟩ := F.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hu.fintypeLinearCombination_injective)
  let L := Fintype.linearCombination ℚ (X : ι → MvPolynomial ι ℚ)
  let A := Fintype.linearCombination ℚ (X : J → MvPolynomial J ℚ)
  let B := fun j ↦ L (g (Pi.single j 1))
  have he : (aeval B).comp (aeval (A ∘ u)) = AlgHom.id ℚ (MvPolynomial ι ℚ) := by
    ext i : 1
    have hi : g (u i) = Pi.single i 1 := by
      have h := LinearMap.congr_fun hg (Pi.single i 1)
      simpa [F] using h
    have hmul (j : J) (r : ℚ) : r • (Pi.single j 1 : J → ℚ) = Pi.single j (r * 1) := by
      ext l
      by_cases h : l = j <;> simp [h]
    simp only [AlgHom.comp_apply, aeval_X, Function.comp_apply, AlgHom.id_apply, A,
      Fintype.linearCombination_apply, map_sum, map_smul, B]
    simp only [← map_smul, ← map_sum, hmul, mul_one,
      Finset.univ_sum_single, hi]
    simp [L]
  have hf : (aeval z).comp (aeval (A ∘ u)) = aeval (Fintype.linearCombination ℚ z ∘ u) := by
    ext i : 1
    simp [A, Fintype.linearCombination_apply]
  rw [algebraicIndependent_iff]
  intro P hP
  rw [← hf, AlgHom.comp_apply, map_eq_zero_iff _ hz] at hP
  have h := AlgHom.congr_fun he P
  simpa only [AlgHom.comp_apply, AlgHom.id_apply, hP, map_zero] using h.symm

end RokickiConstant.SparseDeletion
