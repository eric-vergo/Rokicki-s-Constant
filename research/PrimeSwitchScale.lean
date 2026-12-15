/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeSwitchDirected
import research.PrimeLagScale

/-! # Absorb the logarithmic lag cost into the prime discrepancy saving -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Switch
open Template

private theorem absorb {K b T d n M : ℝ} (hK : 0 < K) (hn : 0 < n) (hd : 1 ≤ d)
    (hT : 1 ≤ T) (hs : 12*K*d^3 < b*T)
    (h : b*n ≤ d^2 * (2*(K*n / T^2)*(1 + 2*M + 3*d))) : T ≤ M := by
  by_contra! hm
  have hU : 1 + 2*M + 3*d ≤ 6*d*T := by
    have h₁ := mul_le_mul_of_nonneg_right hd (zero_le_one.trans hT)
    have h₂ := mul_le_mul_of_nonneg_left hT (zero_le_one.trans hd)
    linarith only [hm,hT,h₁,h₂]
  have h₀ : 0 < T := zero_lt_one.trans_le hT
  have hz : b*n ≤ 12*K*d^3*n/T := by
    refine h.trans (le_trans (b := d^2 * (2*(K*n/T^2)*(6*d*T))) ?_ ?_)
    · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hU (by positivity))
        (sq_nonneg _)
    field_simp
    exact le_of_eq (by ring)
  linarith only [(le_div_iff₀ h₀).mp hz,mul_lt_mul_of_pos_right hs hn]

private theorem absorb_scale (A K b c : ℝ) (hK : 0 < K) (hb : 0 < b) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, (d:ℝ) ≤ (log n)^A →
      12*K*(d:ℝ)^3 < b*exp (c*sqrt (log n)) := by
  have ht := (tendsto_exp_mul_div_rpow_atTop (2*(A*3)) c hc).comp
    (tendsto_sqrt_atTop.comp log_top)
  filter_upwards [ht.eventually_gt_atTop (12*K/b),log_top.eventually_gt_atTop 0]
    with n hn hl d hd
  change 12*K/b < exp (c*sqrt (log n)) / (sqrt (log n))^(2*(A*3)) at hn
  rw [Real.rpow_mul (by positivity : 0 ≤ sqrt (log n)) 2 (A*3),Real.rpow_two,
    Real.sq_sqrt hl.le,Real.rpow_mul hl.le,show (3:ℝ) = (3:ℕ) by norm_num,Real.rpow_natCast] at hn
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hd 3)
    (by positivity : 0 ≤ 12*K)) ?_
  linarith only [(div_lt_div_iff₀ hb (by positivity)).mp hn]

theorem shell_of_discrepancy (h : budgetLaw) {K c : ℝ} (hK : 0 < K) (hc : 0 < c)
    (he : ∀ᶠ n : ℕ in atTop, ∀ i ≤ 3*n, |lead i| ≤ K*n*exp (-c * sqrt (log n))) :
    shellLaw := by
  obtain ⟨b,hb,hs⟩ := h 1 zero_lt_one
  refine ⟨c/2,by positivity,fun A hA ↦ ?_⟩
  filter_upwards [he,hs A hA,absorb_scale A K b (c/2) hK hb (by positivity),
    log_power_le ⌈A⌉₊,log_top.eventually_ge_atTop 1,eventually_gt_atTop 0]
    with n he' ht hu hz hl hn d hd hL a ha
  have hd' : d ≤ n := by
    apply Nat.cast_le (α := ℝ) |>.mp
    refine hL.trans (le_trans ?_ hz)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hl (Nat.le_ceil _)
  obtain ⟨f,hf,hf'⟩ := transferLaw_proof n d hd hd' a ha _ (by positivity) he'
  have hs' := ht d hd hL 0 f hf
  rw [show (1:ℝ)+1 = 2 by norm_num,Real.rpow_two] at hs'
  apply absorb (n := n) hK (by positivity) (by exact_mod_cast hd)
    (Real.one_le_exp_iff.mpr (by positivity)) (hu d hL)
  refine hs'.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  rw [← exp_nat_mul,show ((2:ℕ):ℝ) * (c/2 * sqrt (log n)) = c*sqrt (log n) by push_cast;ring,
    div_eq_mul_inv,← Real.exp_neg,← neg_mul]
  exact hf'

end RokickiConstant.MarkedMoments.Lag.Switch
#print axioms RokickiConstant.MarkedMoments.Lag.Switch.shell_of_discrepancy
