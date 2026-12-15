/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.DigitPeakAdjacent
import research.DigitPeakLocal

/-! # Combining the three angular regimes -/

open Filter Topology Real
namespace RokickiConstant.Peak

private theorem negative {r c : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (hc : 0 < c) (he : c ≤ (1-r^2)*(energyMode r 1).re) (hf : 3*(1-r) ≤ c/2)
    {z : ℂ} (hz : ‖z‖ = 1) (h : ‖1+r*z‖ ≤ 3*(1-r)) :
    (1-r)*‖G (r*z)‖ ≤ 1-c/4 := by
  have hx : c ≤ 2*((1-r)*(energyMode r 1).re) := by
    have hh : c ≤ (1+r)*((1-r)*(energyMode r 1).re) := by linarith
    have hp : 0 < (1-r)*(energyMode r 1).re :=
      pos_of_mul_pos_right (hc.trans_le hh) (by positivity)
    exact hh.trans (mul_le_mul_of_nonneg_right (by linarith) hp.le)
  have hs : 2 ≤ ‖1-r*z‖ + ‖1+r*z‖ := by
    have ht := norm_add_le (1-r*z) (1+r*z)
    rwa [show 1-r*z+(1+r*z) = (2:ℂ) by ring,Complex.norm_ofNat] at ht
  have ht := mul_le_mul_of_nonneg_left (adjacent_bound hr hr' hz) (sub_nonneg.mpr hr'.le)
  have hi : (1-r)*(2*r^2/(1-r)) = 2*r^2 := mul_div_cancel₀ _ (by linarith)
  have hu : ‖1-r*z‖ * ((1-r)*‖G (r*z)‖) ≤ 2-c := by
    nlinarith [show r^2 ≤ 1 by nlinarith]
  have hd : 0 < ‖1-r*z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun e ↦ by
    have := congrArg norm e
    rw [norm_one,radial hr hz] at this
    linarith)
  have hq : c ≤ 2 := by
    have := mul_nonneg hd.le (mul_nonneg (sub_nonneg.mpr hr'.le) (norm_nonneg (G (r*z))))
    linarith
  apply le_of_mul_le_mul_left _ hd
  have hb := mul_le_mul_of_nonneg_right (show 2-c/2 ≤ ‖1-r*z‖ by linarith)
    (show 0 ≤ 1-c/4 by linarith)
  exact hu.trans (by nlinarith)

theorem signed_of_mode {β : ℝ} (h : halfDigitMean) (hm : digitModeLowerLaw β) :
    signedPeakLaw := by
  obtain ⟨c,hc,ht⟩ := hm
  refine ⟨min (1/8) (c/4),by positivity,?_⟩
  filter_upwards [ht 1 (by decide), local_bound h (show (0:ℝ) < 3 by norm_num)
    (show (0:ℝ) < 1/2 by norm_num),self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (lt_mem_nhds (by linarith : 1-c/6 < 1)),mem_nhdsWithin_of_mem_nhds
      (lt_mem_nhds zero_lt_one)] with r he hl hr' hh hr
  intro z hz
  have hp := (show 0 < r from hr).le
  have hq : r < 1 := hr'
  change (1-r)*‖G (r*z)‖ ≤ _
  have h₁ := min_le_left (1/8:ℝ) (c/4)
  rcases le_total (2*(1-r)) ‖1-r*z^2‖ with hs|hs
  · linarith [off_phase hp hq hz hs]
  rcases dichotomy hp hq hs with ha|ha
  · linarith [hl z hz ha]
  · have hm' : c ≤ (1-r^2)*(energyMode r 1).re := by simpa using he.1
    have h₂ : 1-c/6 < r := hh
    exact (negative hp hq hc hm' (by linarith) hz ha).trans
      (sub_le_sub_left (min_le_right _ _) _)

end RokickiConstant.Peak

#print axioms RokickiConstant.Peak.signed_of_mode
