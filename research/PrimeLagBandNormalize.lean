/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagBandTaper
import research.PrimeLagBandSquared
import research.PrimeLagBandShort

/-! # A fixed lower bound for the diagonal and small uniform errors -/

open Finset Filter Real ArithmeticFunction
open scoped ArithmeticFunction.Moebius
namespace RokickiConstant.MarkedMoments.Lag.Band

theorem diagonal_lower :
    ∀ᶠ n : ℕ in atTop, n / (4032:ℝ) ≤ scale n * n * test (depth n) 20 1 := by
  obtain ⟨_,_,hb⟩ := primeTestMassLaw_proof
  filter_upwards [density_limit.eventually_const_le (by norm_num : (1:ℝ)/2 < 1),
    depthLaw_proof,eventually_gt_atTop 0,small_scale] with n hl hy hn hs
  unfold density mainScale at hl
  rw [interval_count,mul_div_cancel_right₀ _ (by positivity : (n:ℝ) ≠ 0)] at hl
  change 1/2 ≤ scale n * Real.log n at hl
  have h₁ := mul_le_mul_of_nonneg_left hy.2.2.1 hs.1
  have h₂ := mul_le_mul_of_nonneg_left (hb _ hy.1).1 hs.1
  rw [mul_right_comm]
  linarith only [mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg n)]

private theorem normalize {L H N s : ℝ} {A : ℕ} (hl : 300000 ≤ L)
    (hh : H ≤ L^A) (hn : 0 ≤ N) (hs : 0 ≤ s) (hu : s*L ≤ 2)
    (he : 800000*exp 6 * (1+Real.log (4*H)) ≤ L) :
    (1+2*H) * (N / L^(A+1)) + 2 * (|s*N| * (2*exp 6*(1+Real.log (4*H)))) ≤ N/50000 := by
  have hp : 0 < L := by linarith
  have h1 : (1+2*H) * (N / L^(A+1)) ≤ N/100000 := by
    have h₂ : 1+2*H ≤ 3*L^A := by linarith only [hh,one_le_pow₀ (by linarith : 1 ≤ L) (n := A)]
    refine (mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ N / L^(A+1))).trans ?_
    rw [pow_succ,← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ N * L^A)]
  have h2 := mul_le_mul_of_nonneg_left he hs
  rw [abs_of_nonneg (mul_nonneg hs hn)]
  linarith only [h1,mul_le_mul_of_nonneg_right (h2.trans hu) hn]

theorem tapered_bound {P : ℕ → ℕ → ℝ} (hr : shiftRate P) (A : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ H : ℕ, 0 < H → (H:ℝ) ≤ (Real.log n)^A →
      |shiftProjection H (symShift (oddPrime (2*n)) (P n) (scaled n)) -
        scale n * n * test (depth n) 20 1| ≤ n / 50000 := by
  filter_upwards [hr A (A+1),depthLaw_proof,scale_bound,small_scale,
    short_log (A+1) 1 (by positivity : 0 ≤ 800000 * exp 6),
    log_top.eventually_ge_atTop 300000] with n hh hy hu hs he hl H hp hH
  have h₁ : ((4*H:ℕ):ℝ) ≤ (Real.log n)^(A+1) := by
    push_cast
    rw [pow_succ,mul_comm (4:ℝ)]
    exact mul_le_mul hH (by linarith only [hl]) (by norm_num)
      ((Nat.cast_nonneg _).trans hH)
  have h₂ := he (4*H) (by omega) h₁
  push_cast at h₂
  rw [pow_one] at h₂
  exact (covarianceError_proof _ H hy.1 _ _ _
    (fun h hw ↦ hh h ((Nat.cast_le.mpr hw).trans hH))).trans
      (normalize hl hH (Nat.cast_nonneg _) hs.1 hu h₂)

end RokickiConstant.MarkedMoments.Lag.Band
#print axioms RokickiConstant.MarkedMoments.Lag.Band.diagonal_lower
#print axioms RokickiConstant.MarkedMoments.Lag.Band.tapered_bound
