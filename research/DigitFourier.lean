/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.DigitLagPolynomial
import research.DigitParseval

/-! # Exact angular Fourier coefficients from lagged products -/

open Filter Topology Real Finset MeasureTheory
open scoped ComplexConjugate
namespace RokickiConstant

theorem lagDigit_bounds (d i : ℕ) : 0 ≤ lagDigit d i ∧ lagDigit d i ≤ 1 := by
  unfold lagDigit
  exact ⟨by positivity,(mul_le_of_le_one_left (by positivity)
    (by exact_mod_cast rokickiDigit_le_one i)).trans (by exact_mod_cast rokickiDigit_le_one (i+d))⟩

theorem lag_summable {s : ℝ} (hs : 0 ≤ s) (hs' : s < 1) (d : ℕ) :
    Summable (fun i ↦ lagDigit d i * s^i) := by
  apply Summable.of_norm_bounded (summable_geometric_of_lt_one hs hs')
  intro i
  rw [Real.norm_of_nonneg (mul_nonneg (lagDigit_bounds d i).1 (pow_nonneg hs _))]
  exact mul_le_of_le_one_left (by positivity) (lagDigit_bounds d i).2

private theorem digitPoly_limit {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (x : ℝ) :
    Tendsto (fun N ↦ digitPoly r N x) atTop (𝓝 (radialF r x)) :=
  ((summable_digitSeries_iff _).mpr ((radial_norm hr x).trans_lt hr')).hasSum.tendsto_sum_nat

private theorem digitPoly_bound {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (N : ℕ) (x : ℝ) :
    ‖digitPoly r N x‖ ≤ (1-r)⁻¹ := by
  have hg := hasSum_geometric_of_lt_one hr hr'
  have ht (k : ℕ) : ‖digitTerm r k x‖ ≤ r^k := by
    rw [digitTerm,norm_mul,norm_pow,radial_norm hr,pow_succ]
    have hd : ‖(rokickiDigit k : ℂ)‖ ≤ 1 := by exact_mod_cast rokickiDigit_le_one k
    exact (mul_le_of_le_one_left (by positivity) hd).trans
      (mul_le_of_le_one_right (by positivity) hr'.le)
  exact (norm_sum_le _ _).trans ((sum_le_sum fun k _ ↦ ht k).trans
    ((hg.summable.sum_le_tsum _ (fun k _ ↦ pow_nonneg hr k)).trans_eq hg.tsum_eq))

private theorem integral_mode_limit {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (d : ℕ) :
    Tendsto (fun N ↦ ∫ x in -π..π, digitPoly r (N+d) x * conj (digitPoly r N x) * modePhase d x)
      atTop (𝓝 (∫ x in -π..π, modePhase d x * ((‖radialF r x‖^2 : ℝ) : ℂ))) := by
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ ↦ ((1-r)⁻¹)^2)
  · refine Eventually.of_forall fun N ↦ ?_
    have hc (n : ℕ) : Continuous (digitPoly r n) :=
      continuous_finsetSum _ (fun k _ ↦ digitTerm_continuous r k)
    exact (((hc (N+d)).mul (hc N).star).mul (modePhase_continuous d)).aestronglyMeasurable
  · refine Eventually.of_forall fun N ↦ ae_of_all _ fun x _ ↦ ?_
    rw [norm_mul,norm_mul,modePhase_norm,mul_one,Complex.norm_conj,pow_two]
    exact mul_le_mul (digitPoly_bound hr hr' _ _) (digitPoly_bound hr hr' _ _)
      (norm_nonneg _) (by have := sub_pos.mpr hr'; positivity)
  · exact intervalIntegrable_const
  · refine ae_of_all _ fun x _ ↦ ?_
    have ht := digitPoly_limit hr hr' x
    rw [Complex.sq_norm,← Complex.mul_conj,mul_comm (modePhase d x)]
    exact ((ht.comp (tendsto_add_atTop_nat d)).mul ht.star).mul_const _

theorem digitFourierLaw_proof : digitFourierLaw := by
  intro d r hr hr'
  have hs := lag_summable (sq_nonneg r) (pow_lt_one₀ hr hr' (by decide : (2:ℕ) ≠ 0)) d
  have ht := hs.hasSum.tendsto_sum_nat.ofReal.const_mul ((2*π:ℂ)*(r:ℂ)^(d+2))
  have hh := integral_mode_limit hr hr' d
  simp_rw [integral_phased_poly] at hh
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow] at ht
  have he := tendsto_nhds_unique hh ht
  unfold energyMode
  change (∫ θ in -π..π, modePhase d θ * ((‖radialF r θ‖^2 : ℝ) : ℂ)) / _ = _
  rw [he,Complex.ofReal_mul,Complex.ofReal_pow]
  have hp : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

end RokickiConstant

#print axioms RokickiConstant.digitFourierLaw_proof
