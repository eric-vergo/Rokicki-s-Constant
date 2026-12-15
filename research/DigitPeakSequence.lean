/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.DigitPeakRaw
import research.DigitPeakSequenceTargets

/-! # Approaching the asymptotic maximum requires a subradial chord -/

open Filter Topology
namespace RokickiConstant.Peak

private theorem local_close {r ε : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (he : 0 < ε)
    (hu : 1-ε < r) {z : ℂ} (hz : ‖z‖ = 1)
    (hd : ‖1-z‖ < ε*(1-r)) (hg : (1-r)*‖G (r*z)‖ ≤ ε) :
    dist ((1-r)*‖digitSeries (r*z)‖) (1/2) < 2*ε := by
  have ha : 1-r ≤ ‖1-r*z‖ := by
    simpa only [norm_one,radial hr hz] using norm_sub_norm_le (1:ℂ) (r*z)
  have hb : ‖1-r*z‖ ≤ (1-r) + ε*(1-r) := by
    rw [show 1-r*z = (1-z) + (↑(1-r):ℂ)*z by push_cast; ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul,hz,mul_one,Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr hr'.le)]
    linarith
  have ho := sub_pos.mpr hr'
  have hp := ho.trans_le ha
  have hh := norm_sub_le ((r:ℂ)*z/(1-r*z)) (G (r*z))
  rw [show (r:ℂ)*z/(1-r*z) - G (r*z) = 2*digitSeries (r*z) by unfold G; ring,
    norm_mul,Complex.norm_ofNat,norm_div,radial hr hz] at hh
  have hq := norm_sub_le (G (r*z)) (-(2*digitSeries (r*z)))
  rw [show G (r*z) - -(2*digitSeries (r*z)) = (r:ℂ)*z/(1-r*z) by unfold G; ring,
    norm_neg,norm_mul,Complex.norm_ofNat,norm_div,radial hr hz] at hq
  have ht : r-ε ≤ (1-r)*(r/‖1-r*z‖) := by
    rw [← mul_div_assoc,le_div_iff₀ hp]
    have hi := mul_le_mul_of_nonneg_right hr'.le
      (sub_nonneg.mpr ha)
    nlinarith [mul_le_mul_of_nonneg_left ha he.le]
  have hs : (1-r)*(r/‖1-r*z‖) ≤ 1 := by
    rw [← mul_div_assoc,div_le_iff₀ hp]
    linarith [mul_le_of_le_one_right ho.le hr'.le]
  rw [Real.dist_eq,abs_lt]
  constructor
  · linarith [mul_le_mul_of_nonneg_left hq ho.le]
  · linarith [mul_le_mul_of_nonneg_left hh ho.le]

theorem sequence_of_raw (h : halfDigitMean) (hp : rawPeakLaw) : peakSequenceLaw := by
  intro r z hr hz
  have h₀ := hr.eventually (mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one))
  have h₁ := hr.eventually self_mem_nhdsWithin
  constructor
  · intro ht
    apply Metric.tendsto_nhds.mpr
    intro ε he
    obtain ⟨c,hc,hb⟩ := hp ε he
    filter_upwards [h₁,hr.eventually hb,ht.eventually (lt_mem_nhds
      (show (1:ℝ)/2-c < 1/2 by linarith))] with n hn hh hu
    have hq : 0 < 1-r n := sub_pos.mpr hn
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity),div_lt_iff₀ hq]
    exact lt_of_not_ge fun e ↦ (not_lt_of_ge (hh _ (hz n) e)) hu
  · intro ht
    apply Metric.tendsto_nhds.mpr
    intro ε he
    let u := ε/2
    have hu : 0 < u := by unfold u; positivity
    filter_upwards [h₀,h₁,hr.eventually (local_bound h (show 0 < 1+u by positivity) hu),
      hr.eventually (mem_nhdsWithin_of_mem_nhds (lt_mem_nhds
        (show 1-u < 1 by linarith))),ht.eventually (gt_mem_nhds hu)]
      with n h₀ h₁ hl h₂ hd
    have ha : 0 ≤ r n := (show 0 < r n from h₀).le
    have hb : r n < 1 := h₁
    have hc : ‖1-z n‖ < u*(1-r n) := (div_lt_iff₀ (sub_pos.mpr hb)).mp hd
    rw [show ε = 2*u by unfold u; ring]
    apply local_close ha hb hu h₂ (hz n) hc
    apply hl _ (hz n)
    rw [show 1-r n*z n = (1-z n) + (↑(1-r n):ℂ)*z n by push_cast; ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul,hz,mul_one,Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr hb.le)]
    linarith

end RokickiConstant.Peak

#print axioms RokickiConstant.Peak.sequence_of_raw
