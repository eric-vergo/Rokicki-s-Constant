/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.external.PrimeLagNearLinear
import research.PrimeLagHighTrim

/-! # Exact linear lag cost from control of the signed residual -/

open Filter Finset Real
namespace RokickiConstant.MarkedMoments
open Lag Lag.Band Lag.Band.High

theorem primeLagLinear_of_signedTail (h : signedTailLaw) : primeLagLinearLaw := by
  obtain ⟨r,hr₀,K,hK,h⟩ := h
  obtain ⟨_,_,h0⟩ := sizedLaw_proof r hr₀
  obtain ⟨V,hv,hs⟩ := lagProgressions_proof
  let κ := (1/(504*(r:ℝ)))/16
  have hk : 0 < κ := by unfold κ; positivity
  let c := κ/(8*K)
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c/4,by positivity,fun A _ ↦ ?_⟩
  let B := ⌈A⌉₊
  have hz := ((hs B).const_mul 4).add ((log_power_small (B+B)).const_mul 2)
  simp only [mul_zero,add_zero] at hz
  filter_upwards [h B,h0 B,hv,log_top.eventually_ge_atTop 1,log_power_le B,
    cutoff_top.eventually_ge_atTop 4,hz.eventually_le_const hc]
      with n ht hu hq hl hn hr hz' d hd hD a ha
  have hL : (d:ℝ) ≤ (log n)^B := hD.trans (by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hl (Nat.le_ceil _))
  obtain ⟨hh,hb,hp,_⟩ := hu d hd hL
  have ht' := ht d hd hL
  dsimp only at ht'
  push_cast at hb hp hh
  have h₀ := trimTransferLaw_proof n _ d _ κ K hK hh hb hp ht'
  have hE : c*n ≤ (d:ℝ)*lagMatches n d := by
    unfold c
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    exact h₀.trans_eq (by ring)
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

theorem fixedLagLinear_of_shell (h : primeLagLinearLaw) : fixedLagLinearLaw := by
  obtain ⟨c,hc,hs⟩ := h
  refine ⟨c/3,by positivity,fun d hd ↦ ?_⟩
  have ht : Tendsto (fun N : ℕ ↦ N/2) atTop atTop := by
    refine tendsto_atTop.2 fun k ↦ ?_
    filter_upwards [eventually_ge_atTop (2*k)] with n hn
    omega
  filter_upwards [ht.eventually (hs 1 zero_le_one),
    ht.eventually ((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (d:ℝ)),
    eventually_ge_atTop 2] with N hn hl hN a ha
  have hcard : lagCount (N/2) d a ≤
      #{i ∈ range (N-d) | rokickiDigit i = a ∧ rokickiDigit (i+d) = a} := by
    refine card_le_card (filter_subset_filter _ fun i hi ↦ mem_range.mpr ?_)
    have := mem_Ico.mp hi
    omega
  have hn' : (N:ℝ) ≤ 3 * ((N/2:ℕ):ℝ) := by exact_mod_cast (show N ≤ 3*(N/2) by omega)
  refine le_trans ?_ ((hn d hd (by simpa using hl) a ha).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcard) (by positivity)))
  linarith only [mul_le_mul_of_nonneg_left hn' hc.le]

end RokickiConstant.MarkedMoments
#print axioms RokickiConstant.MarkedMoments.primeLagLinear_of_signedTail
#print axioms RokickiConstant.MarkedMoments.fixedLagLinear_of_shell
