/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.DigitTurnTargets

/-! # Extracting one digit by integration on each turn -/

open Filter Topology Real Finset MeasureTheory
open scoped ComplexConjugate
namespace RokickiConstant.Angular

noncomputable def wave (k : ℤ) (t : ℝ) : ℂ :=
  Complex.exp (Complex.ofReal (t * (k:ℝ)) * Complex.I)

theorem wave_norm (k : ℤ) (t : ℝ) : ‖wave k t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem wave_continuous (k : ℤ) : Continuous (wave k) := by
  unfold wave
  fun_prop

theorem wave_mul (k j : ℤ) (t : ℝ) : wave k t * wave j t = wave (k+j) t := by
  rw [wave,wave,wave,← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem wave_add (k : ℤ) (t θ : ℝ) : wave k (t+θ) = wave k t * wave k θ := by
  rw [wave,wave,wave,← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem integral_wave (k : ℤ) :
    (∫ θ in -π..π, wave k θ) = if k = 0 then (2*π:ℂ) else 0 := by
  split
  · rename_i hk
    simp [wave,hk,intervalIntegral.integral_const]
    ring
  · rename_i hk
    unfold wave
    rw [intervalIntegral.integral_comp_mul_right (fun t : ℝ ↦ Complex.exp (t*Complex.I))
      (by exact_mod_cast hk : (k:ℝ) ≠ 0),neg_mul,integral_exp_mul_I_eq_sin,
      mul_comm π,Real.sin_int_mul_pi]
    simp

theorem sum_turn {f : ℕ → ℝ → ℂ} {g : ℕ → ℝ} (hf : ∀ n, Continuous (f n))
    (hg : Summable g) (h : ∀ n t, ‖f n t‖ ≤ g n) :
    (∫ t in -π..π, ∑' n, f n t) = ∑' n, ∫ t in -π..π, f n t := by
  have hp : -π ≤ π := neg_le_self pi_pos.le
  simp only [intervalIntegral.integral_of_le hp]
  symm
  apply integral_tsum_of_summable_integral_norm
  · exact fun n ↦ (hf n).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  · refine Summable.of_nonneg_of_le (fun n ↦ integral_nonneg fun t ↦ norm_nonneg _) ?_
      (hg.mul_left (π - -π))
    intro n
    rw [← intervalIntegral.integral_of_le hp]
    have hs := intervalIntegral.integral_mono_on (μ := volume) hp ((hf n).norm.intervalIntegrable _ _)
      (intervalIntegrable_const (c := g n)) (fun t _ ↦ h n t)
    rwa [intervalIntegral.integral_const,smul_eq_mul] at hs

noncomputable def tone (a : ℕ → ℝ) (r : ℝ) (n : ℕ) (θ : ℝ) : ℂ :=
  ((a n * r^(n+1) : ℝ) : ℂ) * wave (n+1) θ

theorem series_tone (a : ℕ → ℝ) (r θ : ℝ) :
    weightedSeries a (r * Complex.exp (θ * Complex.I)) = ∑' n, tone a r n θ := by
  apply tsum_congr
  intro n
  rw [tone,wave,mul_pow,← Complex.exp_nat_mul]
  push_cast
  ring_nf

theorem tone_norm {a : ℕ → ℝ} (ha : ∀ n, |a n| ≤ 1) {r : ℝ} (hr : 0 ≤ r)
    (hr' : r < 1) (n : ℕ) (θ : ℝ) : ‖tone a r n θ‖ ≤ r^n := by
  rw [tone,norm_mul,wave_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_mul,
    abs_of_nonneg (pow_nonneg hr _)]
  exact (mul_le_of_le_one_left (by positivity) (ha n)).trans
    (pow_le_pow_of_le_one hr hr'.le (by omega))

theorem tone_continuous (a : ℕ → ℝ) (r : ℝ) (n : ℕ) : Continuous (tone a r n) :=
  (wave_continuous _).const_mul _

theorem extract {a : ℕ → ℝ} (ha : ∀ n, |a n| ≤ 1) {r : ℝ} (hr : 0 ≤ r)
    (hr' : r < 1) (m : ℕ) :
    (∫ θ in -π..π, weightedSeries a (r * Complex.exp (θ * Complex.I)) *
      wave (-(m+1:ℤ)) θ) = ((a m * r^(m+1) : ℝ) : ℂ) * (2*π:ℂ) := by
  simp_rw [series_tone, ← tsum_mul_right]
  rw [sum_turn (f := fun n θ ↦ tone a r n θ * wave (-(m+1:ℤ)) θ)
    (fun n ↦ (tone_continuous a r n).mul (wave_continuous _))
    (summable_geometric_of_lt_one hr hr') (fun n θ ↦ by
      rw [norm_mul,wave_norm,mul_one]
      exact tone_norm ha hr hr' n θ)]
  simp_rw [tone,mul_assoc,wave_mul,intervalIntegral.integral_const_mul,integral_wave]
  rw [tsum_eq_single m]
  · simp
  · intro n hn
    rw [ite_eq_right (show (n:ℤ)+1 + -(m+1:ℤ) ≠ 0 by omega),mul_zero]

end RokickiConstant.Angular
