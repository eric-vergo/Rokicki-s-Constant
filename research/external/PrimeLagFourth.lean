/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.external.PrimeLag
import research.PrimeLagFourth
import research.PrimeLagBandTargets

/-! # Conditional fourth-moment prime application -/

open Filter Real
namespace RokickiConstant.MarkedMoments.Lag

private theorem fourth_matches {κ C : ℝ} (hk : 0 < κ) (hC : 0 < C)
    {n d : ℕ} (h : κ^4 * n^3 ≤ (256:ℝ) * C * d^4 * (lagMatches n d:ℝ)^3) :
    min 1 (κ^4 / (256*C)) * n ≤ (d:ℝ)^((4:ℝ)/3) * lagMatches n d := by
  let c := min 1 (κ^4 / (256*C))
  have hc : 0 < c := by unfold c; positivity
  have hu : c^3 ≤ κ^4 / (256*C) :=
    (pow_le_of_le_one hc.le (min_le_left _ _) (by decide : (3:ℕ) ≠ 0)).trans (min_le_right _ _)
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (3:ℕ) ≠ 0)).mp
  rw [mul_pow,mul_pow,← Real.rpow_mul_natCast (Nat.cast_nonneg _),
    show (4:ℝ)/3 * ((3:ℕ):ℝ) = (4:ℕ) by norm_num,Real.rpow_natCast]
  refine (mul_le_mul_of_nonneg_right hu (by positivity)).trans ?_
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [h]

theorem fourth_of_input (hv : fourthInput) : primeLagFourthLaw := by
  obtain ⟨κ,C,hk,hC,h⟩ := hv
  obtain ⟨V,hv,hs⟩ := lagProgressions_proof
  let c := min 1 (κ^4 / (256*C))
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
  have hx : (d:ℝ)^((4:ℝ)/3) ≤ (log n)^(B*2) := by
    rw [pow_mul]
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hL 2)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd) (by norm_num)
  obtain ⟨H,hh,hb,T,hp,hm⟩ := hu d hd hL
  have hE := fourth_matches hk hC (fourthTransferLaw_proof n H d T κ C hk hC hh hn₀ hb hp hm)
  change c * n ≤ _ at hE
  have hd' : d ≤ n := by exact_mod_cast hL.trans hn
  have hb' := balance hr hd' ha hq
  have hv' : 0 ≤ V n := by
    obtain ⟨E,hE,_,he⟩ := hq
    exact (Finset.sum_nonneg fun _ _ ↦ hE _).trans he
  rw [← mul_div_assoc,← mul_div_assoc,← add_div,div_le_iff₀ (by positivity),pow_add] at hz'
  have hsmall : 4 * ((d:ℝ)^((4:ℝ)/3) * V n) + 2 * ((d:ℝ)^((4:ℝ)/3) * d) ≤ c*n := by
    refine le_trans ?_ hz'
    gcongr
  linarith only [hE,hsmall,mul_le_mul_of_nonneg_left hb'
    (show 0 ≤ (d:ℝ)^((4:ℝ)/3) by positivity)]

theorem fourth_of_bands (h : Band.bandInput) : primeLagFourthLaw := by
  obtain ⟨b,B,_,_,κ,C,hk,hC,h⟩ := h
  apply fourth_of_input
  refine ⟨κ,C,hk,hC,fun A ↦ ?_⟩
  filter_upwards [h A] with n hn d hd hD
  obtain ⟨hh,hb,hp,hm⟩ := hn d hd hD
  exact ⟨_,hh,hb,_,hp,hm⟩

end RokickiConstant.MarkedMoments.Lag
#print axioms RokickiConstant.MarkedMoments.Lag.fourth_of_input
#print axioms RokickiConstant.MarkedMoments.Lag.fourth_of_bands
