/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.DigitProfile
import research.DigitOrthogonal

/-! # Exact full-circle normalization and its radial asymptotic -/

open Filter Topology Real Finset MeasureTheory
namespace RokickiConstant

private theorem term_bound {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (n : ℕ) (x : ℝ) :
    ‖digitTerm r n x‖ ≤ r^n := by
  rw [digitTerm,norm_mul,norm_pow,radial_norm hr,pow_succ]
  have hd : ‖(rokickiDigit n : ℂ)‖ ≤ 1 := by exact_mod_cast rokickiDigit_le_one n
  exact (mul_le_of_le_one_left (by positivity) hd).trans
    (mul_le_of_le_one_right (by positivity) hr'.le)

theorem radial_continuous {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) : Continuous (radialF r) :=
  continuous_tsum (digitTerm_continuous r) (summable_geometric_of_lt_one hr hr')
    (term_bound hr hr')

theorem radial_bound {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (x : ℝ) :
    ‖radialF r x‖ ≤ (1-r)⁻¹ := by
  have hg := hasSum_geometric_of_lt_one hr hr'
  have hb := fun n ↦ term_bound hr hr' n x
  have hs := Summable.of_norm_bounded hg.summable hb
  exact (norm_tsum_le_tsum_norm hs.norm).trans
    ((hs.norm.tsum_le_tsum hb hg.summable).trans_eq hg.tsum_eq)

theorem digitParsevalLaw_proof : digitParsevalLaw := by
  intro r hr hr'
  let p (N : ℕ) (x : ℝ) := ∑ k ∈ range N, digitTerm r k x
  have hc (N : ℕ) : Continuous (p N) :=
    continuous_finsetSum _ (fun k _ ↦ digitTerm_continuous r k)
  have ht (x : ℝ) : Tendsto (fun N ↦ p N x) atTop (𝓝 (radialF r x)) := by
    have hh := (summable_digitSeries_iff ((r:ℂ)*Complex.exp (x*Complex.I))).mpr
      ((radial_norm hr x).trans_lt hr')
    exact hh.hasSum.tendsto_sum_nat
  have hb (N : ℕ) (x : ℝ) : ‖p N x‖ ≤ (1-r)⁻¹ := by
    have hg := hasSum_geometric_of_lt_one hr hr'
    exact (norm_sum_le _ _).trans ((sum_le_sum fun i _ ↦ term_bound hr hr' i x).trans
      ((hg.summable.sum_le_tsum _ (fun i _ ↦ pow_nonneg hr i)).trans_eq hg.tsum_eq))
  have hlim : Tendsto (fun N ↦ ∫ x in -π..π, ‖p N x‖^2) atTop (𝓝 (arcMass r π)) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ ((1-r)⁻¹)^2)
    · exact Eventually.of_forall fun N ↦ ((hc N).norm.pow 2).aestronglyMeasurable
    · refine Eventually.of_forall fun N ↦ ae_of_all _ fun x _ ↦ ?_
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hb N x) _
    · exact intervalIntegrable_const
    · exact ae_of_all _ fun x _ ↦ (ht x).norm.pow 2
  have hr₂ : ‖(r:ℂ)^2‖ < 1 := by
    rw [norm_pow,Complex.norm_real,Real.norm_of_nonneg hr]
    exact pow_lt_one₀ hr hr' (by decide)
  have hright := (((summable_digitSeries_iff _).mpr hr₂).hasSum.tendsto_sum_nat).const_mul
    (2*π:ℂ)
  have heq : (arcMass r π : ℂ) = (2*π:ℂ)*digitSeries ((r:ℂ)^2) := by
    apply tendsto_nhds_unique hlim.ofReal
    refine hright.congr' (Eventually.of_forall fun N ↦ ?_)
    simpa only [intervalIntegral.integral_ofReal,p] using (integral_digit_poly r N).symm
  simpa using congrArg Complex.re heq

theorem digitEnergy_of_density (h : halfDigitMean) : digitEnergyLaw := by
  have hr : Tendsto (fun r : ℝ ↦ r) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
  have hpos : ∀ᶠ r : ℝ in 𝓝[<] 1, 0 < r := hr.eventually (lt_mem_nhds (by norm_num))
  have hr₂ : Tendsto (fun r : ℝ ↦ r^2) (𝓝[<] 1) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using hr.pow 2,?_⟩
    filter_upwards [hpos,self_mem_nhdsWithin] with r hr hr'
    exact pow_lt_one₀ hr.le hr' (by decide : (2:ℕ) ≠ 0)
  have hp := digit_profile_along h hr₂ (tendsto_const_nhds (x := (0:ℝ)))
  have hlim : Tendsto (fun r : ℝ ↦ (1-r^2) * (digitSeries ((r:ℂ)^2)).re)
      (𝓝[<] 1) (𝓝 (1/2)) := by
    have hh := Complex.continuous_re.continuousAt.tendsto.comp hp
    norm_num [radialF,Function.comp_def,Complex.div_re,Complex.normSq_apply] at hh
    simpa [pow_two] using hh
  have hfinal := (hlim.const_mul (2*π)).div (hr.const_add 1) (by norm_num)
  rw [show 2*π*(1/2)/(1+1) = π/2 by ring] at hfinal
  refine hfinal.congr' ?_
  filter_upwards [hpos,self_mem_nhdsWithin] with r hr hr'
  simp only [Pi.div_apply,digitParsevalLaw_proof _ hr.le hr']
  field_simp
  ring

end RokickiConstant

#print axioms RokickiConstant.digitParsevalLaw_proof
#print axioms RokickiConstant.digitEnergy_of_density
