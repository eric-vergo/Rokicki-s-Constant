/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.external.PrimeLagNearLinear
import research.PrimeLagHighOffCenter
import research.PrimeLagIntervalPick
import research.external.PrimeLagLinear

/-! # A single qualifying width per interval gives the exact lag bound -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Band.High

private theorem weighted_error {K C W m H n : ℝ}
    (hk : 1 ≤ K) (hu : 16*C*W/(1/16128) ≤ K) (hh : 0 ≤ H) (hn : 0 ≤ n) :
    C * (W * m^4 * H * n) ≤ (K*m)^4 * ((1/16128) * H * n / 16) := by
  have h₁ := (div_le_iff₀ (by norm_num : (0:ℝ) < 1/16128)).mp
    (hu.trans (by simpa only [pow_one] using pow_le_pow_right₀ hk (by decide : 1 ≤ 4)))
  linarith only [mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ m^4 * H * n)]

theorem linear_matches (h : someOffTailLaw) :
    ∃ c : ℝ, 0 < c ∧ ∀ A : ℕ, ∀ᶠ n : ℕ in atTop, ∀ d : ℕ,
      1 ≤ d → (d:ℝ) ≤ (log n)^A → c*n ≤ (d:ℝ)*lagMatches n d := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨V,hV,he⟩ := centerErrorLaw_proof
  obtain ⟨W,_,hw⟩ := sizedLaw_proof 2 (by decide)
  obtain ⟨K,hk,ht⟩ := h (max 1 (max V (16*V*W/(1/16128))))
  obtain ⟨hk₁,hk₂⟩ := max_le_iff.mp hk
  obtain ⟨hk₃,hk₄⟩ := max_le_iff.mp hk₂
  have hp := zero_lt_one.trans_le hk₁
  refine ⟨(1/16128)/(8*K*C),by positivity,fun A ↦ ?_⟩
  let B := A+1
  filter_upwards [he,hw B,ht A,log_top.eventually_ge_atTop 225792,log_power_le (B*2+2),
    log_top.eventually_ge_atTop C] with n hc hs hv hl hn hl' d hd hh
  obtain ⟨m,hm,ht'⟩ := hv d hd hh
  have hm₀ : 1 ≤ m := hd.trans (mem_Icc.mp hm).1
  have hL : 0 < log n := by linarith only [hl]
  have hx : (m:ℝ) ≤ (log n)^B := by
    refine (Nat.cast_le.mpr (mem_Icc.mp hm).2).trans ?_
    rw [Nat.cast_mul,pow_succ,mul_comm (C:ℝ)]
    gcongr
  let H := sampleWidth n m
  let T := windowTest n H (level 2 n) 20
  have hH : H ≤ oddPrime n := by
    refine le_trans (Nat.ceil_le.mpr (le_trans ?_ hn)) (shell_start n).le
    rw [pow_add,pow_mul (log n) B 2]
    refine le_trans (b := log n * ((log n)^B)^2 * log n) (by gcongr) (le_of_eq (by ring))
  have hu : V ≤ K*m := hk₃.trans (le_mul_of_one_le_right hp.le (by exact_mod_cast hm₀))
  have h₁ := hc H hH (K*m) hu
  have h₂ := hs m hm₀ hx
  norm_num only [Nat.cast_mul,Nat.cast_ofNat,show (112896:ℝ)*2 = 225792 by norm_num,
    show (2:ℕ)*2 = 4 by decide,show (1:ℝ)/(504*2)/16 = 1/16128 by norm_num] at h₂
  obtain ⟨ha,hb,hproj,h₃⟩ := h₂
  change weightedEven 2 n H T ≤ W * (m:ℝ)^4 * H * n at h₃
  have h₄ := h₁.trans ((mul_le_mul_of_nonneg_left h₃ hV.le).trans
    (weighted_error hk₁ hk₄ (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
  have h₅ := le_of_mul_le_mul_left h₄ (by positivity)
  have hu' : residual n H T (K*m) ≤ (1/16128) * H * n / 8 := by
    change offTail n H (K*m) ≤ (1/16128) * H * n / 16 at ht'
    linarith only [h₅,ht']
  have hf := wider_transfer hp hd hm ha hb hproj hu'
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  exact hf.trans_eq (by ring)

end RokickiConstant.MarkedMoments.Lag.Band.High
#print axioms RokickiConstant.MarkedMoments.Lag.Band.High.linear_matches
