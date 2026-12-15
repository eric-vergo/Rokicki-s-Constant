/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.external.PrimeLagLinear
import research.PrimeLagHighOffCenter

/-! # The signed residual away from the prime anchor suffices for linear lag cost -/

open Filter Real
namespace RokickiConstant.MarkedMoments
namespace Lag.Band.High

private theorem clip_budget {K C W d H n : ℝ}
    (hk : 1 ≤ K) (hu : 16*C*W/(1/16128) ≤ K) (hh : 0 ≤ H) (hn : 0 ≤ n) :
    C * (W * d^4 * H * n) ≤ (K*d)^4 * ((1/16128) * H * n / 16) := by
  have h₁ := (div_le_iff₀ (by norm_num : (0:ℝ) < 1/16128)).mp
    (hu.trans (by simpa only [pow_one] using pow_le_pow_right₀ hk (by decide : 1 ≤ 4)))
  linarith only [mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ d^4 * H * n)]

theorem signedTail_of_offTail (h : offTailLaw) : signedTailLaw := by
  obtain ⟨C,hC,he⟩ := centerErrorLaw_proof
  obtain ⟨W,_,hw⟩ := sizedLaw_proof 2 (by decide)
  obtain ⟨K,hk,ht⟩ := h (max 1 (max C (16*C*W/(1/16128))))
  obtain ⟨hk₁,hk₂⟩ := max_le_iff.mp hk
  obtain ⟨hk₃,hk₄⟩ := max_le_iff.mp hk₂
  have hp := zero_lt_one.trans_le hk₁
  refine ⟨2,by decide,K,hp,fun A ↦ ?_⟩
  filter_upwards [he,hw A,ht A,log_top.eventually_ge_atTop 225792,log_power_le (A*2+2)]
    with n hc hs hv hl hn d hd hh
  let H := ⌈(225792:ℝ)*d^2*log n⌉₊
  let T := windowTest n H (level 2 n) 20
  have hL : 0 < log n := by linarith only [hl]
  have hH : H ≤ oddPrime n := by
    refine le_trans (Nat.ceil_le.mpr (le_trans ?_ hn)) (shell_start n).le
    rw [pow_add,pow_mul (log n) A 2]
    refine le_trans (b := log n * ((log n)^A)^2 * log n) (by gcongr) (le_of_eq (by ring))
  have hu : C ≤ K*d := hk₃.trans (le_mul_of_one_le_right hp.le (by exact_mod_cast hd))
  have h₁ := hc H hH (K*d) hu
  have h₂ := hv d hd hh
  have h₃ := (hs d hd hh).2.2.2
  norm_num only [Nat.cast_mul,Nat.cast_ofNat,show (112896:ℝ)*2 = 225792 by norm_num,
    show (2:ℕ)*2 = 4 by decide] at h₃
  change weightedEven 2 n H T ≤ W * (d:ℝ)^4 * H * n at h₃
  have h₄ := h₁.trans ((mul_le_mul_of_nonneg_left h₃ hC.le).trans
    (clip_budget hk₁ hk₄ (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
  have h₅ := le_of_mul_le_mul_left h₄ (by positivity)
  norm_num only [Nat.cast_ofNat,show (112896:ℝ)*2 = 225792 by norm_num,
    show (1:ℝ)/(504*2)/16 = 1/16128 by norm_num]
  change residual n H T (K*d) ≤ (1/16128) * H * n / 8
  change offTail n H (K*d) ≤ (1/16128) * H * n / 16 at h₂
  linarith only [h₅,h₂]

end Lag.Band.High

theorem primeLagLinear_of_offTail (h : Lag.Band.High.offTailLaw) : primeLagLinearLaw :=
  primeLagLinear_of_signedTail (Lag.Band.High.signedTail_of_offTail h)

end RokickiConstant.MarkedMoments
#print axioms RokickiConstant.MarkedMoments.Lag.Band.High.signedTail_of_offTail
#print axioms RokickiConstant.MarkedMoments.primeLagLinear_of_offTail
