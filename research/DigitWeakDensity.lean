/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.DigitWeakTargets
import research.DigitParseval

/-! # Testing weak convergence on the Fourier characters -/

open Filter Topology Real MeasureTheory
namespace RokickiConstant.Angular

local instance : Fact (0 < 2*π) := ⟨by positivity⟩

private theorem weighted_continuous {w : ℝ → ℝ} (hw : Continuous w) (f : AngleTest) :
    Continuous (fun x : ℝ ↦ f (x : AddCircle (2*π)) * (w x : ℂ)) :=
  (f.continuous.comp (AddCircle.continuous_mk' _)).mul (Complex.continuous_ofReal.comp hw)

private theorem mean_le {w : ℝ → ℝ} (hw : Continuous w) (hp : ∀ x, 0 ≤ w x) (f : AngleTest) :
    ‖angleMean w f‖ ≤ ‖f‖ := by
  have ha := neg_le_self pi_pos.le
  have hm := intervalIntegral.integral_nonneg (μ := volume) ha (fun x _ ↦ hp x)
  rw [angleMean,norm_div,Complex.norm_real,Real.norm_of_nonneg hm]
  by_cases hz : (∫ x in -π..π, w x) = 0
  · rw [hz,div_zero]
    exact norm_nonneg _
  apply (div_le_iff₀ (lt_of_le_of_ne hm (Ne.symm hz))).mpr
  rw [← intervalIntegral.integral_const_mul]
  apply le_trans (intervalIntegral.norm_integral_le_integral_norm ha)
  apply intervalIntegral.integral_mono_on ha ((weighted_continuous hw f).norm.intervalIntegrable _ _)
    ((hw.const_mul _).intervalIntegrable _ _)
  intro x _
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (hp x)]
  exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm _) (hp x)

private noncomputable def average {w : ℝ → ℝ} (hw : Continuous w) : AngleTest →ₗ[ℂ] ℂ where
  toFun := angleMean w
  map_add' f g := by
    simp only [angleMean,ContinuousMap.add_apply,add_mul]
    rw [intervalIntegral.integral_add ((weighted_continuous hw f).intervalIntegrable _ _)
      ((weighted_continuous hw g).intervalIntegrable _ _),add_div]
  map_smul' c f := by
    simp only [angleMean,ContinuousMap.smul_apply,smul_eq_mul,RingHom.id_apply,mul_assoc]
    rw [intervalIntegral.integral_const_mul,mul_div_assoc]

noncomputable def atRadius (r : ℝ) (f : AngleTest) : ℂ :=
  angleMean (fun θ ↦ ‖radialF r θ‖^2) f

noncomputable def candidate (f : AngleTest) : ℂ := (f 0 + angleMean (fun _ ↦ 1) f)/2

private noncomputable def target : AngleTest →ₗ[ℂ] ℂ where
  toFun := candidate
  map_add' f g := by
    have hw : Continuous (fun _ : ℝ ↦ (1:ℝ)) := continuous_const
    change ((f+g) 0 + average hw (f+g))/2 = (f 0 + average hw f)/2 + (g 0 + average hw g)/2
    rw [map_add,ContinuousMap.add_apply]
    ring
  map_smul' c f := by
    have hw : Continuous (fun _ : ℝ ↦ (1:ℝ)) := continuous_const
    change ((c • f) 0 + average hw (c • f))/2 = c * ((f 0 + average hw f)/2)
    rw [map_smul,ContinuousMap.smul_apply,smul_eq_mul,smul_eq_mul]
    ring

private theorem target_le (f : AngleTest) : ‖target f‖ ≤ ‖f‖ := by
  change ‖candidate f‖ ≤ _
  rw [candidate,norm_div,Complex.norm_ofNat]
  apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
  apply le_trans (norm_add_le _ _)
  rw [mul_two]
  exact add_le_add (f.norm_coe_le_norm _) (mean_le continuous_const (fun _ ↦ zero_le_one) f)

private noncomputable def family (r : ℝ) : AngleTest →ₗ[ℂ] ℂ :=
  if h : 0 ≤ r ∧ r < 1 then average ((radial_continuous h.1 h.2).norm.pow 2) else 0

private theorem family_le (r : ℝ) (f : AngleTest) : ‖family r f‖ ≤ ‖f‖ := by
  unfold family
  split
  · rename_i h
    exact mean_le ((radial_continuous h.1 h.2).norm.pow 2) (fun _ ↦ sq_nonneg _) f
  · simp

theorem weak_of_characters
    (h : ∀ n : ℤ, Tendsto (fun r ↦ atRadius r (fourier n)) (𝓝[<] 1) (𝓝 (candidate (fourier n)))) :
    angularWeakLimit := by
  have he (f : AngleTest) : ∀ᶠ r in 𝓝[<] (1:ℝ), family r f = atRadius r f := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)]
      with r hr' hr
    rw [family,dite_eq_left (show 0 ≤ r ∧ r < 1 from ⟨(show 0 < r from hr).le,hr'⟩)]
    rfl
  let S := Submodule.span ℂ (Set.range (fourier (T := 2*π)))
  have hs (f : AngleTest) (hf : f ∈ S) :
      Tendsto (fun r ↦ family r f) (𝓝[<] 1) (𝓝 (target f)) := by
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨n,rfl⟩ := hx
      exact (h n).congr' ((he _).mono fun r hr ↦ hr.symm)
    | zero => simp
    | add x y _ _ hx hy => simpa only [map_add] using hx.add hy
    | smul c x _ hx => simpa only [map_smul,smul_eq_mul] using hx.const_mul c
  intro f
  apply Tendsto.congr' (he f)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hc : f ∈ closure (S : Set AngleTest) := by
    change f ∈ S.topologicalClosure
    rw [show S.topologicalClosure = ⊤ from span_fourier_closure_eq_top]
    exact Submodule.mem_top
  obtain ⟨g,hg,hfg⟩ := Metric.mem_closure_iff.mp hc (ε/3) (by positivity)
  filter_upwards [Metric.tendsto_nhds.mp (hs g hg) (ε/3) (by positivity)] with r hr
  have h₁ : dist (family r f) (family r g) < ε/3 := by
    rw [dist_eq_norm,← map_sub]
    exact (family_le r _).trans_lt (by rwa [← dist_eq_norm])
  have h₂ : dist (target g) (target f) < ε/3 := by
    rw [dist_comm, dist_eq_norm, ← map_sub]
    exact (target_le _).trans_lt (by rwa [← dist_eq_norm])
  change dist (family r f) (target f) < ε
  exact (dist_triangle4 _ (family r g) (target g) _).trans_lt (by linarith)

end RokickiConstant.Angular
