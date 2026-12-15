/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeSwitchAffineCharge

/-! # The logarithmic buffer loss is absorbed in the prime switch bound -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Switch.Affine
open Template

private theorem absorb {T L h b x : ℝ} (hx : 0 ≤ x) (hh : 0 ≤ h)
    (hd : 1 ≤ b) (hl : L ≤ b) (hu : h ≤ b)
    (he : 4*b < T) (h₀ : T^2 ≤ b + L*(2*x+h)) : T ≤ x := by
  by_contra! hnot
  have ht : 1 ≤ T := by linarith
  have h₁ : 2*x+h ≤ 3*T := by linarith
  have h₂ := mul_le_mul hl h₁ (by positivity) (by linarith)
  linarith only [h₀,h₂,mul_lt_mul_of_pos_right he (by linarith : 0 < T),
    mul_le_mul_of_nonneg_left ht (by linarith : 0 ≤ b)]

private theorem buffer_scale (A c : ℝ) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, 4*(log n)^A < exp (c*sqrt (log n)) := by
  have ht := (tendsto_exp_mul_div_rpow_atTop (2*A) c hc).comp
    (tendsto_sqrt_atTop.comp log_top)
  filter_upwards [ht.eventually_gt_atTop 4,log_top.eventually_gt_atTop 0] with n hn hl
  change 4 < exp (c*sqrt (log n)) / (sqrt (log n))^(2*A) at hn
  rw [Real.rpow_mul (by positivity : 0 ≤ sqrt (log n)) 2 A,Real.rpow_two,Real.sq_sqrt hl.le] at hn
  exact (lt_div_iff₀ (by positivity)).mp hn

theorem relationLaw_of_shell (hs : shellLaw) (hf : chargeLaw) : relationLaw := by
  obtain ⟨c,hc,hs⟩ := hs
  refine ⟨c/2,by positivity,fun A hA ↦ ?_⟩
  filter_upwards [hs A hA,buffer_scale A (c/2) (by positivity)]
    with n hn he y M u s t P h L hrel hM hP hh ht hL hb a ha
  have hm : 0 < M.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hM)
  have hp : P ≤ L := by
    have hu := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hm) hL
    by_contra! h₀
    exact hu.not_ge (Nat.pow_le_pow_right (by decide) (by omega))
  have hp' : (P:ℝ) ≤ (log n)^A := (Nat.cast_le.mpr (by omega : P ≤ s+h+L)).trans hb
  have h₁ := (hn P hP hp' 0 (by decide)).trans (Nat.cast_le.mpr
    (hf y M u s t P h n L hrel ht hL a ha))
  push_cast at hb h₁
  apply absorb (b := (s:ℝ)+h+L) (L := L) (h := h) (by positivity)
    (by positivity) (by exact_mod_cast (show 1 ≤ s+h+L by omega)) (by linarith)
    (by linarith) (lt_of_le_of_lt (by linarith only [hb]) he)
  rw [← Real.exp_nat_mul,show ((2:ℕ):ℝ)*(c/2*sqrt (log n)) = c*sqrt (log n) by push_cast; ring]
  linarith only [h₁]

end RokickiConstant.MarkedMoments.Lag.Switch.Affine
#print axioms RokickiConstant.MarkedMoments.Lag.Switch.Affine.relationLaw_of_shell
