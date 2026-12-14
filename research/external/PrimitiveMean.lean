/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PrimitiveMeanTargets
import BoundedGaps.BombieriVinogradov.Analytic.VaughanPrimitiveMeanEquationOneOne

/-! # The unweighted primitive mean from the prepared prime-number-theory build -/

open Finset Real BoundedGaps.Maynard
namespace RokickiConstant.MarkedMoments

private noncomputable def endpointBound (x d : ℕ) (χ : DirichletCharacter ℂ d) : ℝ := by
  classical
  exact if h : χ.IsPrimitive then primitiveRawEndpointMaximum x d ⟨χ,h⟩ else 0

private theorem mass_le_weight (x d : ℕ) (hd : 0 < d) :
    primitiveMass (endpointBound x) d ≤ primitiveRawMeanValueWeight x d := by
  classical
  have he : primitiveMass (endpointBound x) d =
      ∑ χ : primitiveCharacters d, primitiveRawEndpointMaximum x d χ := by
    unfold primitiveMass
    apply sum_congr rfl
    intro χ _
    simp [endpointBound, χ.property]
  rw [he]
  apply le_mul_of_one_le_left (sum_primitiveRawEndpointMaximum_nonneg x d)
  exact (one_le_div (by exact_mod_cast Nat.totient_pos.mpr hd)).mpr
    (by exact_mod_cast Nat.totient_le d)

theorem primitiveMeanLaw_proof : primitiveMeanLaw := by
  refine ⟨vaughanPrimitiveMeanEquationOneOneConstant (log 4 + 4),
    vaughanPrimitiveMeanEquationOneOneConstant_nonneg _, ?_⟩
  intro x Q hx hQ
  refine ⟨endpointBound x, ?_, ?_, ?_⟩
  · intro d χ
    unfold endpointBound
    split
    · exact primitiveRawEndpointMaximum_nonneg _ _ _
    · exact le_rfl
  · intro d χ hχ y hy
    have ht : 2 ≤ x := by omega
    unfold endpointBound
    rw [dif_pos hχ, primitiveRawEndpointMaximum, dif_pos ht]
    exact le_sup' (fun t ↦ ‖twistedChebyshevSum t d χ‖) hy
  · have h := primitiveRawMeanValueCumulative_nat_le_equationOneOne hx hQ
    rw [primitiveRawMeanValueCumulative, Nat.floor_natCast, mul_assoc] at h
    refine le_trans ?_ h
    refine (sum_le_sum (fun d hd ↦ mass_le_weight x d (mem_Icc.mp hd).1)).trans ?_
    exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_left (Nat.zero_le _))
      (fun d _ _ ↦ primitiveRawMeanValueWeight_nonneg _ _)

end RokickiConstant.MarkedMoments

#print axioms RokickiConstant.MarkedMoments.primitiveMeanLaw_proof
