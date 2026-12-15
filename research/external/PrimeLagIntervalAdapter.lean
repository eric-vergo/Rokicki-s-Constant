/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.external.PrimeLagInterval

/-! # The conditional exact loss under one interval mean bound -/

open Filter Finset Real
namespace RokickiConstant.MarkedMoments
open Lag Lag.Band Lag.Band.High

theorem primeLagLinear_of_good_width (h : someOffTailLaw) : primeLagLinearLaw := by
  obtain ⟨c,hc,h⟩ := linear_matches h
  obtain ⟨V,hv,hs⟩ := lagProgressions_proof
  refine ⟨c/4,by positivity,fun A _ ↦ ?_⟩
  let B := ⌈A⌉₊
  have hz := ((hs B).const_mul 4).add ((log_power_small (B+B)).const_mul 2)
  simp only [mul_zero,add_zero] at hz
  filter_upwards [h B,hv,log_top.eventually_ge_atTop 1,log_power_le B,
    cutoff_top.eventually_ge_atTop 4,hz.eventually_le_const hc]
      with n ht hq hl hn hr hz' d hd hD a ha
  have hL : (d:ℝ) ≤ (log n)^B := hD.trans (by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hl (Nat.le_ceil _))
  have hE := ht d hd hL
  have hd' : d ≤ n := by exact_mod_cast hL.trans hn
  have hn₀ := hd.trans_le hd'
  have hb' := balance hr hd' ha hq
  have hv' : 0 ≤ V n := by
    obtain ⟨E,hE,_,he⟩ := hq
    exact (Finset.sum_nonneg fun _ _ ↦ hE _).trans he
  rw [← mul_div_assoc,← mul_div_assoc,← add_div,div_le_iff₀ (by positivity),pow_add] at hz'
  have hsmall : 4 * (d * V n) + 2 * ((d:ℝ) * d) ≤ c*n := by
    refine le_trans ?_ hz'
    gcongr
  linarith only [hE,hsmall,mul_le_mul_of_nonneg_left hb' (Nat.cast_nonneg (α := ℝ) d)]

theorem Lag.Band.High.intervalTransferLaw_proof : intervalTransferLaw :=
  ⟨some_of_average,primeLagLinear_of_good_width⟩

theorem linear_of_average (h : averagedOffTailLaw) : primeLagLinearLaw ∧ fixedLagLinearLaw :=
  have hs := primeLagLinear_of_good_width (some_of_average h)
  ⟨hs,fixedLagLinear_of_shell hs⟩

#print Lag.Band.High.sampleWidth
#print Lag.Band.High.averagedOffTailLaw
#print Lag.Band.High.someOffTailLaw
#print Lag.Band.High.intervalTransferLaw

end RokickiConstant.MarkedMoments
#print axioms RokickiConstant.MarkedMoments.Lag.Band.High.intervalTransferLaw_proof
#print axioms RokickiConstant.MarkedMoments.linear_of_average
