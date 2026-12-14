/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.MassConvolution

/-! # Removing the folded-weight hypothesis from the energy estimate -/

open Finset Filter Topology ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace RokickiConstant.MarkedMoments

private theorem weightTerm_le (r d : ℕ) (hd : d ∣ r) :
    |((μ r : ℝ)^2 / r.totient^2) * (d * (μ (r/d) : ℝ))| ≤
      (d : ℝ) * (diagonalMass d)^2 * (diagonalMass (r/d))^2 := by
  by_cases hs : Squarefree r
  · have hf := Nat.mul_div_cancel' hd
    obtain ⟨hc, _, hm⟩ := Nat.squarefree_mul_iff.mp (hf.symm ▸ hs : Squarefree (d * (r/d)))
    have he : |(μ (r/d) : ℝ)| = 1 := by rw [moebius_apply_of_squarefree hm]; simp
    rw [abs_mul, abs_of_nonneg (by positivity), abs_mul, he,
      abs_of_nonneg (Nat.cast_nonneg _), mul_one, mul_assoc, ← mul_pow,
      ← diagonalMass_mult.2 hc, hf, diagonalMass_squarefree hs, ← Int.cast_pow,
      moebius_sq_eq_one_of_squarefree hs, Int.cast_one, div_pow, one_pow, mul_comm]
  · rw [moebius_eq_zero_of_not_squarefree hs, Int.cast_zero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, zero_mul,
      abs_zero]
    positivity

theorem ramanujanWeight_le (R B d : ℕ) :
    |ramanujanWeight R B d| ≤ Real.exp 2 * ((d : ℝ) * (diagonalMass d)^2) := by
  unfold ramanujanWeight
  rw [← sum_filter, mul_comm (Real.exp 2)]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((quotient_sum_le (R := R)
    (S := testModuli R B) (filter_subset _ _) d (fun k ↦ (diagonalMass k)^2)
      (fun _ ↦ sq_nonneg _)).trans (diagonalMass_sq_sum R)) (by positivity))
  rw [mul_sum]
  exact sum_le_sum fun r hr ↦ weightTerm_le r d (mem_filter.mp hr).2

private theorem weightSum_le (R B H : ℕ) (f : ℕ → ℕ) (hi : Function.Injective f)
    (hf : ∀ k < H, 1 ≤ f k ∧ f k ≤ 4 * H) :
    ∑ k ∈ range H, |ramanujanWeight R B (f k)| ≤ Real.exp 6 * harmonic (4*H) := by
  have hs : (range H).image f ⊆ Icc 1 (4*H) := by
    intro d hd
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hd
    exact mem_Icc.mpr (hf k (mem_range.mp hk))
  calc
    _ ≤ ∑ d ∈ Icc 1 (4*H), |ramanujanWeight R B d| := by
      have h := sum_le_sum_of_subset_of_nonneg (f := fun d ↦ |ramanujanWeight R B d|)
        hs (fun _ _ _ ↦ abs_nonneg _)
      rwa [sum_image hi.injOn] at h
    _ ≤ ∑ d ∈ Icc 1 (4*H), Real.exp 2 * ((d : ℝ) * (diagonalMass d)^2) :=
        sum_le_sum fun d _ ↦ ramanujanWeight_le _ _ _
    _ ≤ _ := by
      rw [← mul_sum, show (6 : ℝ) = 2 + (2 + 2) by norm_num, Real.exp_add, Real.exp_add,
        mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left (diagonalMass_weighted_sq_sum _) (Real.exp_pos _).le

theorem foldedMassLaw_proof : foldedMassLaw := by
  refine ⟨diagonalMass_sq_sum, ?_, ?_⟩
  · intro R B
    rw [ramanujanMain_zero]
    exact (sum_le_sum_of_subset_of_nonneg (f := ⇑diagonalMass)
      (filter_subset _ _) (fun d _ _ ↦ diagonalMass_nonneg d)).trans (diagonalMass_sum R)
  · intro R B H
    unfold foldedWeight
    refine (sum_le_sum fun k _ ↦ abs_add_le _ _).trans ?_
    rw [sum_add_distrib, mul_assoc, two_mul]
    exact add_le_add
      (weightSum_le R B H (fun k ↦ 2*k+1) (fun a b h ↦ by dsimp at h; omega)
        (fun k h ↦ by omega))
      (weightSum_le R B H (fun k ↦ 2*(2*k+1)) (fun a b h ↦ by dsimp at h; omega)
        (fun k h ↦ by omega))

theorem foldedScaleLaw_proof : foldedScaleLaw := by
  intro H R B Y Z h
  have hl := h.const_mul (2 * Real.exp 6)
  rw [mul_zero] at hl
  refine squeeze_zero (fun n ↦ mul_nonneg (abs_nonneg _) (sum_nonneg fun _ _ ↦ abs_nonneg _))
    (fun n ↦ ?_) hl
  have hw : 0 ≤ mainScale n (Y n) (Z n) := by unfold mainScale testScale; positivity
  rw [abs_of_nonneg hw, mul_left_comm (2 * Real.exp 6)]
  apply mul_le_mul_of_nonneg_left _ hw
  exact (foldedMassLaw_proof.2.2 _ _ _).trans
    (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log _) (by positivity))

end RokickiConstant.MarkedMoments

#print axioms RokickiConstant.MarkedMoments.foldedMassLaw_proof
#print axioms RokickiConstant.MarkedMoments.foldedScaleLaw_proof
