/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagSquareTargets

/-! # A finite quadratic transfer by completing two squares -/

open Finset Real
namespace RokickiConstant.MarkedMoments.Lag

theorem charge_le (n H d x : ℕ) : charge n H d x ≤ (window n H x).card := by
  unfold charge
  rw [sum_boole,Nat.cast_le]
  exact card_le_card fun _ hi ↦ (mem_filter.mp hi).2.1

private theorem two_squares {u T D M F d : ℝ} (hu : 0 ≤ u) (hf : 0 ≤ F)
    (hm : F ≤ M) (hd : |D| ≤ d+F) :
    u * (2 * D * T - T^2) ≤ u*d^2 + u^2*F + M*T^2 := by
  have hs : D * T ≤ (d+F) * |T| :=
    (le_abs_self _).trans ((abs_mul D T).le.trans
      (mul_le_mul_of_nonneg_right hd (abs_nonneg _)))
  have h₁ := mul_nonneg hu (sq_nonneg (|T|-d))
  have h₂ := mul_nonneg hf (sq_nonneg (u-|T|))
  rw [sub_sq,sq_abs] at h₁ h₂
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left hs hu,
    mul_le_mul_of_nonneg_right hm (sq_nonneg T)]

theorem weighted_transfer (n H d R : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    u * signedProjection n H R ≤ u * (((oddPrime (2*n):ℝ) + H) * d^2) +
      u^2 * (H * (lagMatches n d : ℝ)) + weightedSquare n H R := by
  unfold signedProjection weightedSquare
  rw [← charge_sum,show u * (((oddPrime (2*n):ℝ) + H) * d^2) =
    ∑ _i ∈ range (oddPrime (2*n) + H), u * d^2 by
      rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_add]; ring,
    mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  exact sum_le_sum fun x _ ↦ two_squares hu (by unfold charge; positivity)
    (charge_le n H d x) (lead_bound n H d x)

theorem matches_of_weighted {n H d R : ℕ} {C : ℝ} (hc : 0 < C) (hh : 0 < H) (hd : 0 < d)
    (hbase : ((oddPrime (2*n):ℝ) + H) * d^2 ≤ H * (n:ℝ) / 16)
    (hm : weightedSquare n H R ≤ C * d^2 * H * (n:ℝ))
    (hp : H * (n:ℝ) / 8 ≤ signedProjection n H R) :
    1 / (1024*C) * n ≤ (d:ℝ)^2 * lagMatches n d := by
  let u := 32 * C * (d:ℝ)^2
  have hu : 0 < u := by unfold u; positivity
  have h := weighted_transfer n H d R hu.le
  have h₁ := mul_le_mul_of_nonneg_left hbase hu.le
  have h₂ := mul_le_mul_of_nonneg_left hp hu.le
  rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < u * H by positivity)
  unfold u at *
  linarith only [h,h₁,h₂,hm]

end RokickiConstant.MarkedMoments.Lag
#print axioms RokickiConstant.MarkedMoments.Lag.matches_of_weighted
