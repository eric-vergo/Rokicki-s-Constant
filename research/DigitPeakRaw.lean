/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.DigitPeakLocal

/-! # Strict gap outside every positive multiple of the radial scale -/

open Filter Topology Real
namespace RokickiConstant.Peak

theorem chord {z : ℂ} (hz : ‖z‖ = 1) (r : ℝ) :
    ‖1-r*z‖^2 = (1-r)^2 + r*‖1-z‖^2 := by
  have h := Complex.sq_norm_sub_sq_re z
  rw [hz] at h
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.mul_re,Complex.mul_im,Complex.one_re,Complex.one_im,Complex.ofReal_re,
    Complex.ofReal_im]
  linear_combination (r-r^2)*h

theorem upper {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) {z : ℂ} (hz : ‖z‖ = 1) :
    2*((1-r)*‖digitSeries (r*z)‖) ≤ (1-r)/‖1-r*z‖ + (1-r)*‖G (r*z)‖ := by
  have he := norm_sub_le ((r:ℂ)*z/(1-r*z)) (G (r*z))
  rw [show (r:ℂ)*z/(1-r*z) - G (r*z) = 2*digitSeries (r*z) by unfold G; ring,
    norm_mul,Complex.norm_ofNat,norm_div,radial hr hz] at he
  have hu := div_le_div_of_nonneg_right hr'.le (norm_nonneg (1-r*z))
  rw [mul_left_comm]
  apply le_trans (mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hr'.le))
  rw [mul_add]
  apply add_le_add_left
  simpa only [← mul_div_assoc,mul_one] using mul_le_mul_of_nonneg_left hu
    (sub_nonneg.mpr hr'.le)

theorem raw_of_signed (h : halfDigitMean) (hs : signedPeakLaw) : rawPeakLaw := by
  intro δ hδ
  obtain ⟨c,hc,hg⟩ := hs
  let t := √(1+δ^2/2)
  have ht : t^2 = 1+δ^2/2 := Real.sq_sqrt (by positivity)
  have hu : 1 < t := by
    have hp : 0 ≤ t := Real.sqrt_nonneg _
    nlinarith [sq_pos_of_pos hδ]
  have hp := zero_lt_one.trans hu
  let η := (1-1/t)/2
  have he : 0 < η := half_pos (sub_pos.mpr ((div_lt_iff₀ hp).mpr (by linarith)))
  refine ⟨min (c/4) (η/2),by positivity,?_⟩
  filter_upwards [hg,local_bound h (show 0 < 2/c by positivity) he,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1))]
    with r hs hl hr' hr
  intro z hz hd
  have hq : r < 1 := hr'
  have hlr : 1/2 < r := hr
  have hr₀ : 0 ≤ r := by linarith
  have hr₁ := sub_pos.mpr hq
  have hupp := upper hr₀ hq hz
  have hd₀ : 0 < ‖1-r*z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun e ↦ by
    have := congrArg norm e
    rw [norm_one,radial hr₀ hz] at this
    linarith)
  rcases le_total ‖1-r*z‖ (2/c*(1-r)) with ha|ha
  · have hh : t*(1-r) ≤ ‖1-r*z‖ := by
      apply le_of_sq_le_sq _ (norm_nonneg _)
      rw [mul_pow,ht,chord hz]
      have hm := pow_le_pow_left₀ (mul_nonneg hδ.le hr₁.le) hd 2
      nlinarith [mul_le_mul_of_nonneg_right hlr.le (sq_nonneg ‖1-z‖)]
    have hv : (1-r)/‖1-r*z‖ ≤ 1/t := by rw [div_le_div_iff₀ hd₀ hp]; linarith
    have hw := hl z hz ha
    have hi := min_le_right (c/4) (η/2)
    unfold η at *
    linarith
  · have hv : (1-r)/‖1-r*z‖ ≤ c/2 := by
      rw [div_le_iff₀ hd₀]
      rw [div_mul_eq_mul_div,div_le_iff₀ hc] at ha
      linarith
    have hw : (1-r)*‖G (r*z)‖ ≤ 1-c := hs z hz
    linarith [min_le_left (c/4) (η/2)]

end RokickiConstant.Peak

#print axioms RokickiConstant.Peak.raw_of_signed
