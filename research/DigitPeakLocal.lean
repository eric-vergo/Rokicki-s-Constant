/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.DigitPeakPhase
import research.DigitAbel

/-! # Uniform error in a chordal neighborhood and the geometric phase dichotomy -/

open Filter Topology Real
namespace RokickiConstant.Peak

theorem local_bound (h : halfDigitMean) {C ε : ℝ} (hC : 0 < C) (he : 0 < ε) :
    ∀ᶠ r : ℝ in 𝓝[<] 1, ∀ z : ℂ, ‖z‖ = 1 → ‖1-r*z‖ ≤ C*(1-r) →
      (1-r)*‖G (r*z)‖ ≤ ε := by
  have ht := small_error_series h (z := fun w : ℂ ↦ w)
    (l := comap (fun w : ℂ ↦ ‖w‖) (𝓝[<] 1)) tendsto_comap
  have hu := eventually_comap.mp (Metric.tendsto_nhds.mp ht (ε/(2*C)) (by positivity))
  filter_upwards [hu,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)] with r hh hr' hr
  intro z hz hc
  have hp : 0 ≤ r := (show 0 < r from hr).le
  have hq : r < 1 := hr'
  specialize hh (r*z) (radial hp hz)
  rw [dist_zero_right,norm_mul,norm_pow,Complex.norm_real,radial hp hz,
    Real.norm_of_nonneg (sub_nonneg.mpr hq.le)] at hh
  have hg : G (r*z) = -2*(1-r*z)*errorSeries (r*z) := by
    rw [G,digit_abel h ((radial hp hz).trans_lt hq)]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  rw [hg,norm_mul,norm_mul,norm_neg,Complex.norm_ofNat]
  calc
    _ ≤ (1-r)*(2*(C*(1-r))*‖errorSeries (r*z)‖) := by gcongr
    _ ≤ ε := by nlinarith only [(lt_div_iff₀ (by positivity : 0 < 2*C)).mp hh]

theorem dichotomy {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) {z : ℂ}
    (h : ‖1-r*z^2‖ ≤ 2*(1-r)) :
    ‖1-r*z‖ ≤ 3*(1-r) ∨ ‖1+r*z‖ ≤ 3*(1-r) := by
  have hs : 2 ≤ ‖1-r*z‖ + ‖1+r*z‖ := by
    have ht := norm_add_le (1-r*z) (1+r*z)
    rwa [show 1-r*z+(1+r*z) = (2:ℂ) by ring,Complex.norm_ofNat] at ht
  have hp : ‖1-r*z‖ * ‖1+r*z‖ ≤ 3*(1-r) := by
    rw [← norm_mul,show (1-r*z)*(1+r*z) = (↑(1-r) : ℂ) + r*(1-r*z^2) by push_cast; ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr hr'.le),
      Complex.norm_real,Real.norm_of_nonneg hr]
    nlinarith [mul_le_of_le_one_left (norm_nonneg (1-r*z^2)) hr'.le]
  rcases le_total 1 ‖1+r*z‖ with ha|ha
  · exact .inl ((le_mul_of_one_le_right (norm_nonneg _) ha).trans hp)
  · exact .inr ((le_mul_of_one_le_left (norm_nonneg _) (by linarith)).trans hp)

theorem off_phase {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) {z : ℂ} (hz : ‖z‖ = 1)
    (h : 2*(1-r) ≤ ‖1-r*z^2‖) :
    (1-r)*‖G (r*z)‖ ≤ 7/8 := by
  have hd : 0 < ‖1-r*z^2‖ := by linarith
  have he : (1-r)*(r/‖1-r*z^2‖) ≤ 1/2 := by
    rw [← mul_div_assoc,div_le_iff₀ hd]
    nlinarith
  have ht := mul_le_mul_of_nonneg_left (phase_bound hr hr' hz) (sub_nonneg.mpr hr'.le)
  have ha : (1-r)*(r/(1-r)) = r := mul_div_cancel₀ _ (by linarith)
  linarith [show (1-r)*(3*(r/(1-r))) = 3*r by rw [mul_left_comm,ha]]

end RokickiConstant.Peak
