/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.DigitTurnExtraction

/-! # Absolute convergence of each successive angular extraction -/

open Filter Topology Real Finset
open scoped ComplexConjugate
namespace RokickiConstant.Angular

noncomputable def amplitude (a : ℕ → ℝ) (r : ℝ) (n : ℕ) (L : List ℕ) : ℝ :=
  ((0 :: L).map fun u ↦ a (n+u) * r^(n+u+1)).prod

theorem amplitude_cons (a : ℕ → ℝ) (r : ℝ) (n u : ℕ) (L : List ℕ) :
    amplitude a r n (u :: L) = amplitude a r n L * (a (n+u) * r^(n+u+1)) := by
  simp [amplitude]
  ring

private theorem amplitude_bound {a : ℕ → ℝ} (ha : ∀ n, |a n| ≤ 1)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (n : ℕ) (L : List ℕ) :
    |amplitude a r n L| ≤ r^n := by
  have h (j : ℕ) : |a j * r^(j+1)| ≤ r^j := by
    rw [abs_mul,abs_of_nonneg (pow_nonneg hr _)]
    exact (mul_le_of_le_one_left (by positivity) (ha j)).trans
      (pow_le_pow_of_le_one hr hr'.le (by omega))
  induction L with
  | nil => simpa [amplitude] using h n
  | cons u L ih =>
    rw [amplitude_cons,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) ((h _).trans (pow_le_one₀ hr hr'.le))).trans ih

private theorem integrate_step {a : ℕ → ℝ} (ha : ∀ n, |a n| ≤ 1) {r : ℝ} (hr : 0 ≤ r)
    (hr' : r < 1) (n u : ℕ) (t : ℝ) (L : List ℕ) :
    (∫ θ in -π..π, wave (-(u:ℤ)) θ * weightedSeries a (r * Complex.exp (θ * Complex.I)) *
      ((amplitude a r n L : ℂ) * wave (-(n+1:ℤ)) (t+θ))) =
      ((amplitude a r n (u::L) : ℂ) * wave (-(n+1:ℤ)) t) * (2*π:ℂ) := by
  have he (θ : ℝ) :
      wave (-(u:ℤ)) θ * weightedSeries a (r * Complex.exp (θ * Complex.I)) *
          ((amplitude a r n L : ℂ) * wave (-(n+1:ℤ)) (t+θ)) =
      ((amplitude a r n L : ℂ) * wave (-(n+1:ℤ)) t) *
        (weightedSeries a (r * Complex.exp (θ * Complex.I)) * wave (-((n+u:ℕ)+1:ℤ)) θ) := by
    rw [wave_add]
    have hw : wave (-((n+u:ℕ)+1:ℤ)) θ = wave (-(u:ℤ)) θ * wave (-(n+1:ℤ)) θ := by
      rw [wave_mul]
      congr 1
      omega
    rw [hw]
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul,extract ha hr hr',amplitude_cons]
  push_cast
  ring

theorem expansion {a : ℕ → ℝ} (ha : ∀ n, |a n| ≤ 1) {r : ℝ} (hr : 0 ≤ r)
    (hr' : r < 1) (L : List ℕ) (t : ℝ) :
    turnProduct (weightedSeries a) r L t =
      ∑' n, (amplitude a r n L : ℂ) * wave (-(n+1:ℤ)) t := by
  induction L generalizing t with
  | nil =>
    rw [turnProduct,series_tone,Complex.conj_tsum]
    apply tsum_congr
    intro n
    simp [tone,wave,amplitude,← Complex.exp_conj]
    ring_nf
    simp
  | cons u L ih =>
    have hg := hasSum_geometric_of_lt_one hr hr'
    have hc : Continuous (fun θ : ℝ ↦ weightedSeries a (r * Complex.exp (θ * Complex.I))) := by
      simp_rw [series_tone]
      exact continuous_tsum (tone_continuous a r) hg.summable (tone_norm ha hr hr')
    have hb (θ : ℝ) : ‖weightedSeries a (r * Complex.exp (θ * Complex.I))‖ ≤ (1-r)⁻¹ := by
      rw [series_tone]
      have hs := Summable.of_nonneg_of_le (fun n ↦ norm_nonneg (tone a r n θ))
        (fun n ↦ tone_norm ha hr hr' n θ) hg.summable
      exact (norm_tsum_le_tsum_norm hs).trans
        ((hs.tsum_le_tsum (fun n ↦ tone_norm ha hr hr' n θ) hg.summable).trans_eq hg.tsum_eq)
    have hp (θ : ℝ) : Complex.exp (Complex.ofReal (-(θ*(u:ℝ))) * Complex.I) = wave (-(u:ℤ)) θ := by
      simp [wave]
    rw [turnProduct]
    simp_rw [ih,hp,← tsum_mul_left]
    let f := fun n (θ : ℝ) ↦ wave (-(u:ℤ)) θ * weightedSeries a (r * Complex.exp (θ * Complex.I)) *
      ((amplitude a r n L : ℂ) * wave (-(n+1:ℤ)) (t+θ))
    have hf (n : ℕ) : Continuous (f n) := ((wave_continuous _).mul hc).mul
      (((wave_continuous _).comp (continuous_const.add continuous_id)).const_mul _)
    have hm (n : ℕ) (θ : ℝ) : ‖f n θ‖ ≤ (1-r)⁻¹ * r^n := by
      unfold f
      simp only [norm_mul,wave_norm,one_mul,mul_one,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul (hb θ) (amplitude_bound ha hr hr' n L) (abs_nonneg _)
        (inv_nonneg.mpr (sub_nonneg.mpr hr'.le))
    rw [sum_turn hf (hg.summable.mul_left _) hm]
    unfold f
    simp_rw [integrate_step ha hr hr']
    rw [tsum_mul_right,mul_div_cancel_right₀ _ (by exact_mod_cast (show (2:ℝ)*π ≠ 0 by positivity))]

end RokickiConstant.Angular
