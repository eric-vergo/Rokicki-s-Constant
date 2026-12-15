/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagHighSquared
import research.PrimeLagBandNormalize

/-! # A positive diagonal and arbitrarily small relative taper errors -/

open Finset Real
namespace RokickiConstant.MarkedMoments.Lag.Band.High

open Filter ArithmeticFunction
open scoped ArithmeticFunction.Moebius
variable {r : ℕ}

noncomputable def share (r : ℕ) : ℝ := 1/(504*r)

theorem share_pos (hr : 2 ≤ r) : 0 < share r := by unfold share; positivity

theorem diagonal_lower (hr : 2 ≤ r) :
    ∀ᶠ n : ℕ in atTop, share r / 4 * n ≤ scale n * n * test (level r n) 20 1 := by
  obtain ⟨_,_,hb⟩ := primeTestMassLaw_proof
  filter_upwards [density_limit.eventually_const_le (by norm_num : (1:ℝ)/2 < 1),
    levelLaw_proof hr,eventually_gt_atTop 0,small_scale] with n hl hy hn hs
  unfold density mainScale at hl
  rw [interval_count,mul_div_cancel_right₀ _ (by positivity : (n:ℝ) ≠ 0)] at hl
  change 1/2 ≤ scale n * Real.log n at hl
  have h₁ := mul_le_mul_of_nonneg_left hy.2.2.1 hs.1
  have h₂ := mul_le_mul_of_nonneg_left (hb _ hy.1).1 hs.1
  change scale n * (share r * _) ≤ _ at h₁
  linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl (share_pos hr).le) (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg n)]


private theorem normalize {L H N s δ : ℝ} {A : ℕ} (hl : 1 ≤ L)
    (hδ : 0 < δ) (hd : 3 ≤ δ*L)
    (hh : H ≤ L^A) (hn : 0 ≤ N) (hs : 0 ≤ s) (hu : s*L ≤ 2)
    (he : (8*exp 6 / δ) * (1+Real.log (4*H)) ≤ L) :
    (1+2*H) * (N / L^(A+1)) + 2 * (|s*N| * (2*exp 6*(1+Real.log (4*H)))) ≤
      2 * δ * N := by
  have hp := zero_lt_one.trans_le hl
  have h1 : (1+2*H) * (N / L^(A+1)) ≤ δ*N := by
    have h₂ : 1+2*H ≤ 3*L^A := by linarith only [hh,one_le_pow₀ hl (n := A)]
    refine (mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ N / L^(A+1))).trans ?_
    rw [pow_succ,← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ N * L^A)]
  have h2 := mul_le_mul_of_nonneg_left he hs
  have h3 := mul_le_mul_of_nonneg_left (h2.trans hu) hδ.le
  rw [abs_of_nonneg (mul_nonneg hs hn)]
  field_simp at h3
  linarith only [h1,mul_le_mul_of_nonneg_right h3 hn]

theorem tapered_bound (hr₀ : 2 ≤ r) {δ : ℝ} (hδ : 0 < δ) {P : ℕ → ℕ → ℝ} (hr : shiftRate r P) (A : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ H : ℕ, 0 < H → (H:ℝ) ≤ (Real.log n)^A →
      |shiftProjection H (symShift (oddPrime (2*n)) (P n) (sample r n)) -
        scale n * n * test (level r n) 20 1| ≤ 2 * δ * n := by
  filter_upwards [hr A (A+1),levelLaw_proof hr₀,scale_bound,small_scale,
    short_log (A+1) 1 (by positivity : 0 ≤ 8 * exp 6 / δ),
    log_top.eventually_ge_atTop 4,log_top.eventually_ge_atTop (3/δ)] with n hh hy hu hs he hl hd H hp hH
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
      (normalize (by linarith only [hl]) hδ ((div_le_iff₀' hδ).mp hd) hH (Nat.cast_nonneg _) hs.1 hu h₂)

end RokickiConstant.MarkedMoments.Lag.Band.High
#print axioms RokickiConstant.MarkedMoments.Lag.Band.High.tapered_bound
