/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.SmoothBridgeTargets
import research.SmoothBins

/-! # Mixed coordinate weights, including negative numerators -/

open Finset
namespace RokickiConstant.MixedPower

theorem outside_mul_smooth (S : Finset ℕ) {a : ℤ} (ha : a ≠ 0) :
    outside S a * smoothPart S a.natAbs = a.natAbs := by
  unfold outside smoothPart
  have hs : a.natAbs.primeFactors \ S = (a.natAbs.primeFactors ∪ S) \ S := by
    ext p
    simp only [mem_sdiff,mem_union]
    tauto
  rw [hs, prod_sdiff subset_union_right, prod_union_eq_left]
  · exact (Nat.prod_primeFactors_pow_factorization (Int.natAbs_ne_zero.mpr ha)).symm
  intro p _ hp
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hp
  simp [hp]

theorem smoothProductLaw_proof : smoothProductLaw := by
  intro S x a D ha hd
  have hp : (0:ℝ) < D := by positivity
  have h₁ : (0:ℝ) < smoothPart S a.natAbs := by exact_mod_cast smoothPart_pos S _
  have h₂ : (0:ℝ) < smoothPart S D := by exact_mod_cast smoothPart_pos S _
  have e₁ : (outside S a : ℝ) * smoothPart S a.natAbs = |(a:ℝ)| := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    exact_mod_cast outside_mul_smooth S ha
  have e₂ : (outside S D : ℝ) * smoothPart S D = D := by
    have e := outside_mul_smooth S (by omega : (D:ℤ) ≠ 0)
    rw [Int.natAbs_natCast] at e
    exact_mod_cast e
  rw [sub_div' hp.ne', mul_comm x, abs_div, abs_of_pos hp,
    (eq_div_iff h₁.ne').mpr e₁, (eq_div_iff h₂.ne').mpr e₂]
  field_simp

theorem smoothWeightLaw_proof : smoothWeightLaw := by
  intro S x a D ha hd
  simpa [smoothResidual, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) a)] using
    smoothProductLaw_proof S x a D (by omega) hd

theorem dyadicWeightLaw_proof : dyadicWeightLaw := by
  intro x a D
  simp only [smoothResidual, smoothPart, prod_singleton, weightedResidual, Int.natAbs_natCast,
    Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat]
  have h : (2:ℝ) ^ D.factorization 2 * ((ordCompl[2] D : ℕ) : ℝ) = D := by
    exact_mod_cast (Nat.ordProj_mul_ordCompl_eq_self D 2 :
      (2:ℕ) ^ D.factorization 2 * ordCompl[2] D = D)
  field_simp
  linear_combination - |(D:ℝ)*x-a| * h

end RokickiConstant.MixedPower

#print axioms RokickiConstant.MixedPower.smoothProductLaw_proof
#print axioms RokickiConstant.MixedPower.smoothWeightLaw_proof
#print axioms RokickiConstant.MixedPower.dyadicWeightLaw_proof
