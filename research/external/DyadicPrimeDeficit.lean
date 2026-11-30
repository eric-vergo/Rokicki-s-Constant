/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.DyadicPrimeDeficitTargets
import ErdosProblems.Erdos696.PrimeCounting
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # The second-order deficit of the dyadic prime count -/

open Filter Topology Real Set MeasureTheory Erdos696
namespace RokickiConstant.Stammer

private noncomputable def weight (x : ℝ) := x / (log x)^2
private noncomputable def difference (x : ℝ) := 2*li x - li (2*x)

private theorem weight_top : Tendsto weight atTop atTop := by
  have h := eventually_log_rpow_le_sqrt 2
  apply tendsto_atTop_mono' atTop _ (tendsto_sqrt_atTop)
  filter_upwards [h,eventually_gt_atTop (1:ℝ)] with x hx hx1
  have hx0 : 0<x := by linarith
  rw [show (2:ℝ)=(2:ℕ) by norm_num, Real.rpow_natCast] at hx
  apply (le_div_iff₀ (sq_pos_of_pos (log_pos hx1))).mpr
  exact (mul_le_mul_of_nonneg_left hx (sqrt_nonneg x)).trans (le_of_eq (mul_self_sqrt hx0.le))

private theorem li_derivative {x : ℝ} (hx : 2≤x) : HasDerivAt li (1/log x) x := by
  apply intervalIntegral.integral_hasDerivAt_right
  · simpa only [one_div] using inv_log_intervalIntegrable hx
  · exact (by fun_prop : Measurable (fun t : ℝ ↦ 1/log t)).stronglyMeasurable.stronglyMeasurableAtFilter
  · have h0 : x ≠ 0 := by linarith
    have h₀ : log x ≠ 0 := (log_pos (by linarith)).ne'
    fun_prop

private theorem derivatives {x : ℝ} (hx : 2 ≤ x) :
    HasDerivAt difference (2*log 2/(log x*log (2*x))) x ∧
      HasDerivAt weight ((1-2/log x)/(log x)^2) x := by
  have hx0 : 0<x := by linarith
  have hlog := log_pos (show 1<x by linarith)
  have h2log := log_pos (by norm_num : (1:ℝ)<2)
  have hx2 := log_pos (show 1<2*x by linarith)
  constructor
  · have h := ((li_derivative hx).const_mul 2).sub
      ((li_derivative (by linarith : 2≤2*x)).comp x ((hasDerivAt_id x).const_mul 2))
    apply h.congr_deriv
    rw [log_mul (by norm_num) hx0.ne']
    field_simp
    ring
  · have hg := (hasDerivAt_log hx0.ne').pow 2
    have hf := (hasDerivAt_id x).div hg (pow_ne_zero 2 hlog.ne')
    apply hf.congr_deriv
    dsimp
    field_simp

private theorem offset_lower {f g df dg : ℝ → ℝ} {a b : ℝ} (hab : a<b)
    (hg : Tendsto g atTop atTop)
    (h : ∀ᶠ x : ℝ in atTop, HasDerivAt f (df x) x ∧ HasDerivAt g (dg x) x ∧
      b*dg x ≤ df x) : ∀ᶠ x : ℝ in atTop, a < f x / g x := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp h
  let F := fun x ↦ f x - b*g x
  have hm : MonotoneOn F (Ici M) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x ↦ df x-b*dg x) (convex_Ici M)
    · exact fun x hx ↦ ((hM x hx).1.sub ((hM x hx).2.1.const_mul b)).continuousAt.continuousWithinAt
    · intro x hx
      have hh := hM x (interior_subset hx)
      exact (hh.1.sub (hh.2.1.const_mul b)).hasDerivWithinAt
    · exact fun x hx ↦ sub_nonneg.mpr (hM x (interior_subset hx)).2.2
  filter_upwards [eventually_ge_atTop M,hg.eventually_gt_atTop 0,
    (hg.const_mul_atTop (sub_pos.mpr hab)).eventually_gt_atTop (-F M)] with x hx hpos hx'
  have hmono := hm (le_refl M) hx hx
  apply (lt_div_iff₀ hpos).mpr
  dsimp [F] at hmono hx'
  linarith

private theorem scaled_derivatives :
    Tendsto (fun x : ℝ ↦ (2*log 2/(log x*log (2*x)))*log x^2) atTop (𝓝 (2*log 2)) ∧
    Tendsto (fun x : ℝ ↦ ((1-2/log x)/log x^2)*log x^2) atTop (𝓝 1) := by
  have hdecay (a : ℝ) := (tendsto_const_nhds (x:=a)).div_atTop tendsto_log_atTop
  constructor
  · have h := (tendsto_const_nhds (x:=2*log 2)).div
      ((tendsto_const_nhds (x:=(1:ℝ))).add (hdecay (log 2))) (by norm_num : (1:ℝ)+0 ≠ 0)
    rw [add_zero,div_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    have hl := log_pos hx
    have h₂ := log_pos (by norm_num : (1:ℝ)<2)
    rw [log_mul (by norm_num) (by linarith : x ≠ 0)]
    dsimp
    field_simp
    ring
  · have h := (tendsto_const_nhds (x:=(1:ℝ))).sub (hdecay 2)
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    have hl := log_pos hx
    field_simp

private theorem difference_ratio : Tendsto (fun x ↦ difference x / weight x) atTop (𝓝 (2*log 2)) := by
  obtain ⟨h₁,h₂⟩ := scaled_derivatives
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨b,hab,hb⟩ := exists_between ha
    have hpos := (h₁.sub (h₂.const_mul b)).eventually (lt_mem_nhds
      (show 0<2*log 2-b*1 by linarith))
    apply offset_lower hab weight_top
    filter_upwards [eventually_ge_atTop (2:ℝ),hpos] with x hx ht
    refine ⟨(derivatives hx).1,(derivatives hx).2,?_⟩
    have hlog := log_pos (show 1<x by linarith)
    apply (mul_le_mul_iff_of_pos_right (sq_pos_of_pos hlog)).mp
    linarith only [ht]
  · intro a ha
    obtain ⟨b,hb,hba⟩ := exists_between ha
    have hpos := ((h₂.const_mul b).sub h₁).eventually (lt_mem_nhds
      (show 0<b*1-2*log 2 by linarith))
    have hneg : ∀ᶠ x : ℝ in atTop, -a < -difference x / weight x := by
      apply offset_lower (neg_lt_neg hba) weight_top
      filter_upwards [eventually_ge_atTop (2:ℝ),hpos] with x hx ht
      refine ⟨(derivatives hx).1.neg,(derivatives hx).2,?_⟩
      have hlog := log_pos (show 1<x by linarith)
      apply (mul_le_mul_iff_of_pos_right (sq_pos_of_pos hlog)).mp
      linarith only [ht]
    simpa only [neg_div,neg_lt_neg_iff] using hneg

/-- The normalized error in the available effective-shape prime counting estimate tends to zero. -/
private theorem sw_scaled {c : ℝ} (hc : 0<c) :
    Tendsto (fun x : ℕ ↦ exp (-c * sqrt (log x)) * log x^2) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 4 c hc).comp
    (tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with x hx
  dsimp only [Function.comp_apply]
  rw [show (4:ℝ)=(4:ℕ) by norm_num,rpow_natCast,show (4:ℕ)=2*2 by decide,pow_mul,
    sq_sqrt (log_nonneg (by exact_mod_cast hx)),mul_comm]

/-- The second-order deficit uses the prime count at the two actual integer endpoints. -/
theorem dyadicPrimeDeficitLaw_proof : dyadicPrimeDeficitLaw := by
  obtain ⟨C,c,hC,hc,_,h⟩ := exists_eventually_primeCounting_sw
  have ht : Tendsto (fun x : ℕ ↦ 2*x) atTop atTop :=
    tendsto_atTop_mono (fun x ↦ by change x ≤ 2*x; omega) tendsto_id
  let err := fun x : ℕ ↦ 2*(x.primeCounting:ℝ)-(2*x).primeCounting - difference x
  have he : ∀ᶠ x : ℕ in atTop,
      |err x| ≤ 4*C*(x:ℝ)*exp (-c*sqrt (log x)) := by
    filter_upwards [h,ht.eventually h,eventually_ge_atTop 2] with x hx h₂ hx2
    have hx0 : (0:ℝ)<x := by exact_mod_cast (show 0<x by omega)
    have hle : exp (-c*sqrt (log (2*x:ℝ))) ≤ exp (-c*sqrt (log x)) := by
      apply exp_monotone
      have hh := sqrt_le_sqrt (log_le_log hx0 (by linarith : (x:ℝ)≤2*x))
      nlinarith [mul_le_mul_of_nonneg_left hh hc.le]
    simp only [Nat.cast_mul,Nat.cast_ofNat,swError] at hx h₂
    have hb := mul_le_mul_of_nonneg_left hle (by positivity : 0≤C*(2*(x:ℝ)))
    rw [abs_le] at hx h₂ ⊢
    dsimp only [err,difference]
    constructor <;> linarith [hx.1,hx.2,h₂.1,h₂.2]
  have he' : Tendsto (fun x : ℕ ↦ err x * log x^2 / x) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun x : ℕ ↦ 4*C*(exp (-c*sqrt (log x))*log x^2))
    · filter_upwards [he,eventually_gt_atTop 0] with x hx hx0
      have hx' : (0:ℝ)<x := by exact_mod_cast hx0
      rw [Real.norm_eq_abs,abs_div,abs_mul,abs_of_nonneg (sq_nonneg (log (x:ℝ))),abs_of_pos hx']
      calc
        _ ≤ (4*C*(x:ℝ)*exp (-c*sqrt (log x)))*log x^2 / x := by gcongr
        _ = 4*C*(exp (-c*sqrt (log x))*log x^2) := by field_simp
    · simpa using (sw_scaled hc).const_mul (4*C)
  have hli := difference_ratio.comp tendsto_natCast_atTop_atTop
  refine (show Tendsto _ _ (𝓝 (2*log 2)) from (by simpa using he'.add hli)).congr ?_
  intro x
  simp only [err,weight,div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

/-- The unscaled deficit ultimately exceeds every fixed constant. -/
theorem tendsto_dyadicPrimeDeficit_atTop :
    Tendsto (fun x : ℕ ↦ 2*(x.primeCounting:ℝ)-(2*x).primeCounting) atTop atTop := by
  have h : Tendsto _ _ _ := dyadicPrimeDeficitLaw_proof
  have hw := weight_top.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlim := h.pos_mul_atTop (by positivity : 0 < 2 * log 2) hw
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with x hx
  have hx' : (1:ℝ) < x := by exact_mod_cast (show 1 < x by omega)
  have hl := log_pos hx'
  dsimp [weight]
  field_simp

end RokickiConstant.Stammer

#print axioms RokickiConstant.Stammer.dyadicPrimeDeficitLaw_proof
