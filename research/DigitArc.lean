/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.DigitParseval

/-! # Fraction of energy inside an angular window of half-width T(1-r) -/

open Filter Topology Real MeasureTheory
namespace RokickiConstant

private noncomputable def window (r t : ℝ) : ℝ :=
  ‖((1-r : ℝ) : ℂ)*radialF r (t*(1-r))‖^2

private theorem window_le_one {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (t : ℝ) :
    ‖window r t‖ ≤ 1 := by
  have hδ := sub_pos.mpr hr'
  unfold window
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  apply pow_le_one₀ (norm_nonneg _)
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hδ.le]
  exact (mul_le_mul_of_nonneg_left (radial_bound hr hr' _) hδ.le).trans_eq (mul_inv_cancel₀ hδ.ne')

private theorem integral_window {r : ℝ} (hr : r < 1) (T : ℝ) :
    (∫ t in -T..T, window r t) = (1-r) * arcMass r (T*(1-r)) := by
  have hδ := sub_pos.mpr hr
  simp only [window,norm_mul,Complex.norm_real,Real.norm_of_nonneg hδ.le,mul_pow]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_right
    (fun x ↦ ‖radialF r x‖^2) hδ.ne',neg_mul,smul_eq_mul,arcMass]
  field_simp

private theorem shape_sq (t : ℝ) :
    ‖1/(2*(1-t*Complex.I))‖^2 = (1/4:ℝ)*(1+t^2)⁻¹ := by
  rw [norm_div,norm_one,norm_mul,div_pow,mul_pow,Complex.sq_norm (1-t*Complex.I)]
  norm_num [Complex.normSq_apply,pow_two]
  ring

theorem scaled_arc_limit (h : halfDigitMean) (T : ℝ) :
    Tendsto (fun r : ℝ ↦ (1-r)*arcMass r (T*(1-r))) (𝓝[<] 1) (𝓝 (arctan T/2)) := by
  let f (t : ℝ) := (1/4:ℝ)*(1+t^2)⁻¹
  have hp : ∀ᶠ r : ℝ in 𝓝[<] 1, 0 ≤ r ∧ r < 1 := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (by norm_num : (0:ℝ)<1)),
      self_mem_nhdsWithin] with r h₁ h₂
    exact ⟨le_of_lt h₁,h₂⟩
  have he : (∫ t in -T..T, f t) = arctan T/2 := by
    unfold f
    rw [intervalIntegral.integral_const_mul,integral_inv_one_add_sq,Real.arctan_neg]
    ring
  have hlim : Tendsto (fun r ↦ ∫ t in -T..T, window r t) (𝓝[<] 1)
      (𝓝 (∫ t in -T..T, f t)) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 1)
    · filter_upwards [hp] with r hr
      have hc := radial_continuous hr.1 hr.2
      have hw : Continuous (window r) := by
        unfold window
        exact (continuous_const.mul (hc.comp (continuous_id.mul continuous_const))).norm.pow 2
      exact hw.aestronglyMeasurable
    · filter_upwards [hp] with r hr
      exact ae_of_all _ fun t _ ↦ window_le_one hr.1 hr.2 t
    · exact intervalIntegrable_const
    · refine ae_of_all _ fun t _ ↦ ?_
      have hh := digit_profile_along h (r := fun r ↦ r) (t := fun _ ↦ t)
        (l := 𝓝[<] 1) tendsto_id tendsto_const_nhds
      simpa only [window,f,shape_sq] using hh.norm.pow 2
  rw [he] at hlim
  exact hlim.congr' (hp.mono fun _ hr ↦ integral_window hr.2 T)

theorem digitArc_of_density (h : halfDigitMean) : digitArcLaw := by
  intro T _
  have hfull : Tendsto (fun r : ℝ ↦ (1-r)*arcMass r π) (𝓝[<] 1) (𝓝 (π/2)) :=
    digitEnergy_of_density h
  have hh := (scaled_arc_limit h T).div hfull (by positivity)
  rw [div_div_div_cancel_right₀ (by norm_num : (2:ℝ) ≠ 0)] at hh
  refine hh.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact mul_div_mul_left _ _ (sub_pos.mpr hr).ne'

theorem digitQuarter_of_arc (h : digitArcLaw) : digitQuarterLaw := by
  have ht := h 1 (by norm_num)
  simp only [one_mul,Real.arctan_one] at ht
  rw [show π/4/π = 1/4 by field_simp] at ht
  exact ht

end RokickiConstant

#print axioms RokickiConstant.digitArc_of_density
#print axioms RokickiConstant.digitQuarter_of_arc
