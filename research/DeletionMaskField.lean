/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.DeletionOrder

/-! # Clearing the coefficients of a relation over the full field of mask differences -/

open Finset Polynomial Real
namespace RokickiConstant.SparseDeletion

private theorem mask_fraction (x : maskField) :
    ∃ p q : MvPolynomial (ℕ → Prop) ℚ, MvPolynomial.aeval maskDiff q ≠ 0 ∧
      MvPolynomial.aeval maskDiff p = x.val * MvPolynomial.aeval maskDiff q := by
  by_cases hx : x.val = 0
  · exact ⟨0, 1, by simp [hx]⟩
  obtain ⟨p, q, he⟩ := (IntermediateField.mem_adjoin_range_iff ℚ maskDiff x.val).mp x.property
  have hq : MvPolynomial.aeval maskDiff q ≠ 0 := fun h ↦ hx (by simpa [h] using he)
  exact ⟨p, q, hq, ((eq_div_iff hq).mp he).symm⟩

theorem maskFieldCriterion_proof : maskFieldCriterion := by
  intro P hP hp
  choose p q hq he using fun i ↦ mask_fraction (P.coeff i)
  let S := range (P.natDegree+1)
  let D := ∏ j ∈ S, MvPolynomial.aeval maskDiff (q j)
  let Q := fun i ↦ p i * ∏ j ∈ S.erase i, q j
  have hd : D ≠ 0 := prod_ne_zero_iff.mpr fun i _ ↦ hq i
  have hv (i : ℕ) (hi : i ∈ S) :
      MvPolynomial.aeval maskDiff (Q i) = (P.coeff i).val * D := by
    unfold Q
    rw [map_mul, map_prod, he i, mul_assoc,
      mul_prod_erase _ (fun j ↦ MvPolynomial.aeval maskDiff (q j)) hi]
  refine orderCriterion_proof P.natDegree Q ?_ ?_
  · rw [hv _ (by simp [S])]
    exact mul_ne_zero (fun h ↦ leadingCoeff_ne_zero.mpr hP (Subtype.ext h)) hd
  · rw [aeval_eq_sum_range] at hp
    rw [← mul_zero D, ← hp, mul_sum]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [hv i hi, Algebra.smul_def]
    change (P.coeff i).val * D * _ = D * ((P.coeff i).val * _)
    ring

theorem switchedCriterion_proof : switchedCriterion := by
  intro a P hP hp
  let t : maskField := ⟨maskDiff a, IntermediateField.subset_adjoin ℚ _ ⟨a, rfl⟩⟩
  let Q := (P.map (algebraMap ℚ maskField)).comp (X + C t)
  have hQ : Q ≠ 0 := comp_X_add_C_ne_zero_iff.mpr (by simpa using hP)
  have he : aeval (primeReading baseline) Q = 0 := by
    unfold Q
    rw [aeval_comp, map_add, aeval_X, aeval_C,
      ← aeval_eq_aeval_map (by exact (IsScalarTower.algebraMap_eq ℚ maskField ℝ).symm)]
    change aeval (primeReading baseline + (primeReading (selector a) - primeReading baseline)) P = 0
    simpa using hp
  have h := maskFieldCriterion_proof Q hQ he
  simpa [Q, natDegree_comp] using h

end RokickiConstant.SparseDeletion
