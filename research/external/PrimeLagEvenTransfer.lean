/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.external.PrimeLag
import research.PrimeLagEvenTransfer

/-! # The two digit counts from the common even-moment inequalities -/

open Filter Real
namespace RokickiConstant.MarkedMoments.Lag

theorem even_of_input {r : ℕ} (hr₀ : 1 ≤ r) (hv : Band.evenInput r) : primeLagEvenLaw r := by
  obtain ⟨B₀,_,κ,C,hk,hC,h⟩ := hv
  obtain ⟨V,hv,hs⟩ := lagProgressions_proof
  let c := min 1 ((κ/4)^(2*r) / C)
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c/4,by positivity,fun A _ ↦ ?_⟩
  let B := ⌈A⌉₊
  have hz := ((hs (B*2)).const_mul 4).add ((log_power_small (B*2+B)).const_mul 2)
  simp only [mul_zero,add_zero] at hz
  filter_upwards [h B,hv,log_top.eventually_ge_atTop 1,log_power_le B,
    cutoff_top.eventually_ge_atTop 4,hz.eventually_le_const hc,eventually_gt_atTop 0]
      with n hu hq hl hn hr hz' hn₀ d hd hD a ha
  have hL : (d:ℝ) ≤ (log n)^B := hD.trans (by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hl (Nat.le_ceil _))
  have hx : (d:ℝ)^((2*(r:ℝ))/(2*r-1)) ≤ (log n)^(B*2) := by
    rw [pow_mul]
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hL 2)
    rw [← Real.rpow_natCast]
    have hr' : 1 ≤ (r:ℝ) := by exact_mod_cast hr₀
    refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd) ?_
    push_cast
    exact (div_le_iff₀ (by linarith)).mpr (by linarith)
  obtain ⟨hh,hb,hp,hm⟩ := hu d hd hL
  have hE := Band.evenTransferLaw_proof r hr₀ n _ d _ κ C hk hC hh hn₀ hb hp hm
  change c * n ≤ _ at hE
  have hd' : d ≤ n := by exact_mod_cast hL.trans hn
  have hb' := balance hr hd' ha hq
  have hv' : 0 ≤ V n := by
    obtain ⟨E,hE,_,he⟩ := hq
    exact (Finset.sum_nonneg fun _ _ ↦ hE _).trans he
  rw [← mul_div_assoc,← mul_div_assoc,← add_div,div_le_iff₀ (by positivity),pow_add] at hz'
  have hsmall : 4 * ((d:ℝ)^((2*(r:ℝ))/(2*r-1)) * V n) +
      2 * ((d:ℝ)^((2*(r:ℝ))/(2*r-1)) * d) ≤ c*n := by
    refine le_trans ?_ hz'
    gcongr
  linarith only [hE,hsmall,mul_le_mul_of_nonneg_left hb'
    (show 0 ≤ (d:ℝ)^((2*(r:ℝ))/(2*r-1)) by positivity)]

end RokickiConstant.MarkedMoments.Lag
#print axioms RokickiConstant.MarkedMoments.Lag.even_of_input
