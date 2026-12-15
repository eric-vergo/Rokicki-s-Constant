/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.DigitAbel

/-! # Uniform profile in the angular window of width proportional to 1-r -/

open Filter Topology Real Complex
namespace RokickiConstant

theorem radial_norm {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    ‖(r:ℂ) * cexp (θ * I)‖ = r := by
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hr,Complex.norm_exp_ofReal_mul_I,mul_one]

private theorem tangent_ne (x : ℝ) : (1:ℂ) - x*I ≠ 0 := by
  intro h
  have hh := congrArg Complex.re h
  simp at hh

theorem digit_profile_along (h : halfDigitMean) {α : Type*} {l : Filter α}
    {r t : α → ℝ} {x : ℝ} (hr : Tendsto r l (𝓝[<] 1)) (ht : Tendsto t l (𝓝 x)) :
    Tendsto (fun a ↦ ((1-r a : ℝ) : ℂ)*radialF (r a) (t a*(1-r a))) l
      (𝓝 (1/(2*(1-x*I)))) := by
  obtain ⟨hr₁,hr₂⟩ := tendsto_nhdsWithin_iff.mp hr
  have hpos := hr₁.eventually (lt_mem_nhds (by norm_num : (0:ℝ) < 1))
  let w (a : α) := ((t a*(1-r a) : ℝ) : ℂ)*I
  let z (a : α) := (r a : ℂ)*cexp (w a)
  let g (a : α) := (1:ℂ) - (r a : ℂ) * (t a * I) * dslope cexp 0 (w a)
  have hw : Tendsto w l (𝓝 0) := by
    simpa [w] using (ht.mul (hr₁.const_sub 1)).ofReal.mul_const I
  have hz : Tendsto z l (𝓝 1) := by
    simpa [z] using hr₁.ofReal.mul hw.cexp
  have hD : Tendsto (fun a ↦ dslope cexp 0 (w a)) l (𝓝 1) := by
    have hd := continuousAt_dslope_same.mpr (Complex.hasDerivAt_exp 0).differentiableAt
    simpa [Function.comp_def,dslope_same,(Complex.hasDerivAt_exp 0).deriv] using hd.tendsto.comp hw
  have hg : Tendsto g l (𝓝 (1-x*I)) := by
    simpa [g] using ((hr₁.ofReal.mul (ht.ofReal.mul_const I)).mul hD).const_sub 1
  have hnorm : ∀ᶠ a in l, ‖z a‖ = r a := hpos.mono fun a ha ↦ radial_norm ha.le _
  have hsmall := small_error_series h (z := z) (hr.congr' (hnorm.mono fun _ hh ↦ hh.symm))
  have hmain := (hz.div (hg.const_mul 2) (mul_ne_zero (by norm_num) (tangent_ne x))).add
    (hg.mul hsmall)
  rw [mul_zero,add_zero] at hmain
  refine hmain.congr' ?_
  filter_upwards [hr₂,hnorm,hg.eventually (eventually_ne_nhds (tangent_ne x))] with a ha he hne
  change r a < 1 at ha
  have hδ : ((1-r a : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (sub_pos.mpr ha).ne'
  have hw' := sub_smul_dslope cexp 0 (w a)
  rw [sub_zero,smul_eq_mul,Complex.exp_zero] at hw'
  have heq : 1-z a = ((1-r a : ℝ) : ℂ)*g a := by
    unfold z g
    rw [eq_add_of_sub_eq' hw'.symm]
    unfold w
    push_cast
    ring
  change z a/(2*g a) + g a * (((1-‖z a‖ : ℝ) : ℂ)^2 * errorSeries (z a)) =
    ((1-r a : ℝ) : ℂ) * digitSeries (z a)
  rw [digit_abel h (he.trans_lt ha),heq,he]
  field_simp

private theorem uniform_of_joint {s : Set ℝ} (hs : IsCompact s) {p : Filter ℝ}
    {F : ℝ → ℝ → ℂ} {f : ℝ → ℂ} (hf : Continuous f)
    (h : ∀ x : ℝ, Tendsto (fun a : ℝ × ℝ ↦ F a.1 a.2) (p ×ˢ 𝓝 x) (𝓝 (f x))) :
    TendstoUniformlyOn F f p s := by
  rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hs,
    tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro x _
  have ht : Tendsto Prod.snd (p ×ˢ 𝓝 x) (𝓝 x) := tendsto_snd
  have hp := (hf.continuousAt.tendsto.comp ht).prodMk_nhds (h x)
  exact (hp.mono_right (nhds_le_uniformity _)).mono_left (prod_mono le_rfl nhdsWithin_le_nhds)

private theorem tangent_continuous :
    Continuous (fun x : ℝ ↦ (1:ℂ) / (2*(1-x*I))) := by
  have hh : Continuous (fun x : ℝ ↦ (2:ℂ)*(1-x*I)) := by fun_prop
  have h₁ : Continuous (fun _x : ℝ ↦ (1:ℂ)) := continuous_const
  have h₀ : ∀ x : ℝ, (2:ℂ)*(1-x*I) ≠ 0 := fun x ↦ mul_ne_zero (by norm_num) (tangent_ne x)
  exact h₁.div hh h₀

theorem digitProfile_of_density (h : halfDigitMean) : digitProfileLaw := by
  intro T _
  apply uniform_of_joint isCompact_Icc
  · exact tangent_continuous
  intro x
  exact digit_profile_along h (r := Prod.fst) (t := Prod.snd) tendsto_fst tendsto_snd

end RokickiConstant

#print axioms RokickiConstant.digitProfile_of_density
