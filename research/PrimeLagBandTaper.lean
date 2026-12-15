/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagBandCovariance
import research.FoldedMass

/-! # Control the signed positive shifts with capped moduli -/

open Finset Filter Real ArithmeticFunction
open scoped ArithmeticFunction.Moebius
namespace RokickiConstant.MarkedMoments.Lag.Band

variable {y : ℕ}

private noncomputable def shiftWeight (y d : ℕ) : ℝ :=
  ∑ r ∈ support y, if d ∣ r then
    ((μ r : ℝ) ^ 2 / r.totient ^ 2) * (d * (μ (r / d) : ℝ)) else 0

private theorem pos_shift (hy : 1 ≤ y) (h : ℕ) (hh : 0 < h) :
    corr y h = ∑ d ∈ h.divisors, shiftWeight y d := by
  unfold corr shiftWeight
  rw [sum_comm (s := h.divisors)]
  apply sum_congr rfl
  intro r hr
  have hr' : 0 < r := (member_mod (support_mem hy hr)).1
  have he : (r.divisors.filter (· ∣ h)) = h.divisors.filter (· ∣ r) := by
    ext d
    simp [Nat.mem_divisors, hh.ne', hr'.ne', and_comm]
  rw [ramanujan, ← sum_filter, ← sum_filter, he, mul_sum]

private theorem weight_four (hy : 1 ≤ y) (d : ℕ) (hd : 4 ∣ d) : shiftWeight y d = 0 := by
  refine sum_eq_zero fun r hr ↦ if_neg fun he ↦ ?_
  exact Nat.squarefree_iff_prime_squarefree.mp (member_mod (support_mem hy hr)).2.2.1
    2 Nat.prime_two (hd.trans he)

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

private theorem weight_le (hy : 1 ≤ y) (d : ℕ) :
    |shiftWeight y d| ≤ Real.exp 2 * ((d : ℝ) * (diagonalMass d)^2) := by
  unfold shiftWeight
  rw [← sum_filter, mul_comm (Real.exp 2)]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((quotient_sum_le (R := y^42)
    (S := support y) (fun _ hr ↦ (mem_filter.mp (sf_subset (mem_filter.mp (support_mem hy hr)).1)).1)
      d (fun k ↦ (diagonalMass k)^2)
      (fun _ ↦ sq_nonneg _)).trans (diagonalMass_sq_sum (y^42))) (by positivity))
  rw [mul_sum]
  exact sum_le_sum fun r hr ↦ weightTerm_le r d (mem_filter.mp hr).2

private theorem weightSum_le (hy : 1 ≤ y) (H : ℕ) (f : ℕ → ℕ) (hi : Function.Injective f)
    (hf : ∀ k < H, 1 ≤ f k ∧ f k ≤ 4 * H) :
    ∑ k ∈ range H, |shiftWeight y (f k)| ≤ Real.exp 6 * harmonic (4*H) := by
  have hs : (range H).image f ⊆ Icc 1 (4*H) := by
    intro d hd
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hd
    exact mem_Icc.mpr (hf k (mem_range.mp hk))
  calc
    _ ≤ ∑ d ∈ Icc 1 (4*H), |shiftWeight y d| := by
      have h := sum_le_sum_of_subset_of_nonneg (f := fun d ↦ |shiftWeight y d|)
        hs (fun _ _ _ ↦ abs_nonneg _)
      rwa [sum_image hi.injOn] at h
    _ ≤ ∑ d ∈ Icc 1 (4*H), Real.exp 2 * ((d : ℝ) * (diagonalMass d)^2) :=
        sum_le_sum fun d _ ↦ weight_le hy _
    _ ≤ _ := by
      rw [← mul_sum, show (6 : ℝ) = 2 + (2 + 2) by norm_num, Real.exp_add, Real.exp_add,
        mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left (diagonalMass_weighted_sq_sum _) (Real.exp_pos _).le

private theorem folded (hy : 1 ≤ y) (H : ℕ) :
    ∑ k ∈ range H, |foldedWeight (shiftWeight y) k| ≤ 2 * exp 6 * harmonic (4*H) := by
  unfold foldedWeight
  refine (sum_le_sum fun k _ ↦ abs_add_le _ _).trans ?_
  rw [sum_add_distrib, mul_assoc, two_mul]
  exact add_le_add
    (weightSum_le hy H (fun k ↦ 2*k+1) (fun a b h ↦ by dsimp at h; omega)
      (fun k h ↦ by omega))
    (weightSum_le hy H (fun k ↦ 2*(2*k+1)) (fun a b h ↦ by dsimp at h; omega)
      (fun k h ↦ by omega))

private noncomputable def taper (H j : ℕ) : ℝ :=
  ((H - 2 * (j + 1) : ℕ) : ℝ) * (-1 : ℝ) ^ (j + 1)

private theorem weighted_error (hy : 1 ≤ y) (H : ℕ) (c δ : ℝ) (C : ℕ → ℝ)
    (h : ∀ h ≤ H, |C h - c * corr y h| ≤ δ) :
    |(∑ j ∈ range H, taper H j * C (2 * (j + 1))) - c * triangularDivisor (shiftWeight y) H| ≤
      H * ((H : ℝ) * δ) := by
  have hd : 0 ≤ δ := (abs_nonneg _).trans (h 0 (Nat.zero_le _))
  unfold triangularDivisor
  rw [mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ range H, (H : ℝ) * δ := by
      apply sum_le_sum
      intro j _
      rw [← pos_shift hy _ (by omega)]
      unfold taper
      rw [mul_left_comm c, ← mul_sub, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
        mul_one, abs_of_nonneg (Nat.cast_nonneg _)]
      by_cases hs : 2 * (j + 1) ≤ H
      · exact mul_le_mul (by exact_mod_cast Nat.sub_le H (2 * (j + 1))) (h _ hs)
          (abs_nonneg _) (Nat.cast_nonneg _)
      · rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero, zero_mul]
        positivity
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

private theorem projection_error (hy : 1 ≤ y) (H : ℕ) (c δ : ℝ) (C : ℕ → ℝ)
    (h : ∀ h ≤ H, |C h - c * corr y h| ≤ δ) :
    |shiftProjection H C - c * corr y 0| ≤
      (1 + 2 * (H : ℝ)) * δ +
        2 * (|c| * ∑ k ∈ range H, |foldedWeight (shiftWeight y) k|) := by
  have h0 := h 0 (Nat.zero_le _)
  by_cases hz : H = 0
  · simpa [hz, shiftProjection] using h0
  let A := ∑ j ∈ range H, taper H j * C (2 * (j + 1))
  have he : |A| ≤ H * ((H : ℝ) * δ) + |c| *
      (H * ∑ k ∈ range H, |foldedWeight (shiftWeight y) k|) := by
    have ha := abs_add_le (A - c * triangularDivisor (shiftWeight y) H)
      (c * triangularDivisor (shiftWeight y) H)
    rw [sub_add_cancel, abs_mul c] at ha
    exact ha.trans (add_le_add (weighted_error hy H c δ C h)
      (mul_le_mul_of_nonneg_left (twistedDivisorLaw_proof _ (weight_four hy) H 0).2 (abs_nonneg _)))
  change |C 0 + 2 * A / H - c * corr y 0| ≤ _
  rw [add_sub_right_comm]
  refine (abs_add_le _ _).trans ((add_le_add_left h0 _).trans ?_)
  rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_nonneg (Nat.cast_nonneg H : (0 : ℝ) ≤ H), ← le_sub_iff_add_le',
    div_le_iff₀ (by positivity)]
  linarith

theorem covarianceError_proof : covarianceError := by
  intro y H hy c δ C h
  have hy' : 1 ≤ y := by omega
  rw [← (covarianceLaw_proof _ hy).1]
  refine (projection_error hy' H c δ C h).trans ?_
  have hh := (folded hy' H).trans (mul_le_mul_of_nonneg_left
    (harmonic_le_one_add_log _) (by positivity))
  push_cast at hh
  gcongr

end RokickiConstant.MarkedMoments.Lag.Band
#print axioms RokickiConstant.MarkedMoments.Lag.Band.covarianceError_proof
