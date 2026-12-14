/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CharacterMatrix
import research.CharacterMatrixTests
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Character powers and separation from singular matrices -/

open scoped Matrix.Norms.Frobenius

namespace RokickiConstant

variable {I K : Type*} [Field K] [CharZero K] [Fintype I]

/-- A singular approximation at the second matrix can be transferred to the first.
Every matrix at distance less than one from the identity is invertible. -/
theorem SameRankGeometry.identitySeparation [DecidableEq I] {A B : Matrix I I ℂ}
    (h : SameRankGeometry B A) : identitySeparation A B := by
  intro C hC
  have herr : ‖B - C‖ ∈ rankErrors A C.rank := by
    rw [← h.2.2]
    exact ⟨C, le_rfl, rfl⟩
  obtain ⟨D, hD, he⟩ := herr
  rw [← he]
  refine le_trans (b := ‖1 - D‖) ?_ (by
    simpa only [sub_add_sub_cancel] using norm_add_le (1 - A) (A - D))
  by_contra! hd
  let : CompleteSpace (Matrix I I ℂ) := FiniteDimensional.completeSpace ℂ _
  have hu : IsUnit D := by
    simpa using (Units.oneSub (1 - D) hd).isUnit
  exact (hD.trans_lt hC).ne (D.rank_of_isUnit hu)

variable {h q : ℕ} [NeZero h] [IsCyclotomicExtension {h} ℚ K]

/-- A full set of primitive powers is precisely a full orbit of coefficient embeddings. -/
theorem sameRankGeometry_powers (ι : K →ₐ[ℚ] ℂ) (τ : K ≃ₐ[ℚ] K)
    (β : I → K) (hβ : ∀ i, β i ^ h = 1) :
    SameRankGeometry
      (Matrix.of fun i (t : (ZMod h)ˣ) ↦ ι (τ (β i)) ^ (t : ZMod h).val)
      (Matrix.of fun i (t : (ZMod h)ˣ) ↦ ι (β i) ^ (t : ZMod h).val) := by
  let E := IsCyclotomicExtension.autEquivPow K
    (Polynomial.cyclotomic.irreducible_rat (NeZero.pos h))
  have he (f : K →ₐ[ℚ] ℂ) : coefficientMatrix f E.symm.toEquiv β =
      Matrix.of fun i (t : (ZMod h)ˣ) ↦ f (β i) ^ (t : ZMod h).val := by
    ext i t
    change f (E.symm t (β i)) = _
    have hx : E.symm t (β i) = β i ^ (E (E.symm t) : ZMod h).val :=
      IsCyclotomicExtension.autEquivPow_apply_of_pow_eq_one K _ _ (hβ i)
    rw [hx, E.apply_symm_apply, map_pow]
    rfl
  have H := (coefficientMatrixLaw_proof ι E.symm.toEquiv β τ).2
  rw [he, he] at H
  exact H

/-- Every unit row of a character of exact order h uses all primitive powers. -/
theorem sameRankGeometry_characterPowerMatrix [NeZero q] (ι : K →ₐ[ℚ] ℂ)
    (τ : K ≃ₐ[ℚ] K) (ψ : DirichletCharacter K q) (hψ : orderOf ψ = h) :
    SameRankGeometry (characterPowerMatrix h (ι.comp τ.toAlgHom) ψ)
      (characterPowerMatrix h ι ψ) := by
  apply sameRankGeometry_powers (h := h) ι τ (fun u : (ZMod q)ˣ ↦ ψ u)
  intro u
  rw [← MulChar.pow_apply_coe, ← hψ, pow_orderOf_eq_one, MulChar.one_apply_coe]

omit [NeZero h] [IsCyclotomicExtension {h} ℚ K] in
/-- In the order-five example, the rows are the four weights used in the trace readings. -/
theorem sameRankGeometry_fifthTraceMatrix [IsCyclotomicExtension {5} ℚ K]
    (ι : K →ₐ[ℚ] ℂ) (τ : K ≃ₐ[ℚ] K) {ζ : K} (hζ : IsPrimitiveRoot ζ 5) :
    SameRankGeometry (fifthTraceMatrix (ι.comp τ.toAlgHom) ζ) (fifthTraceMatrix ι ζ) := by
  have H := sameRankGeometry_powers (h := 5) ι τ (fun i : Fin 4 ↦ ζ ^ (i : ℕ))
    (fun i ↦ by rw [pow_right_comm, hζ.pow_eq_one, one_pow])
  simpa only [fifthTraceMatrix, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, map_pow,
    ← pow_mul, Nat.mul_comm] using H

end RokickiConstant

#print axioms RokickiConstant.SameRankGeometry.identitySeparation
#print axioms RokickiConstant.sameRankGeometry_characterPowerMatrix
#print axioms RokickiConstant.sameRankGeometry_fifthTraceMatrix
