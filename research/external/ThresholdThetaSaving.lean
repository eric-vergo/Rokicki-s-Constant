/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.ThresholdWindowTargets
import BoundedGaps.PrimeNumberTheorem.Analytic.StrongChebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Logarithmic saving for Chebyshev's theta on the prepared analytic pin -/

open Filter Real Asymptotics
open scoped Topology
namespace RokickiConstant.External

/-- The strong natural-endpoint Chebyshev estimate gives the saving used in the
prime-window theorem after removing prime powers. -/
theorem thresholdThetaLogSaving : ErdosResidueTargets.thetaLogSaving := by
  obtain ⟨C,c,_,hc,N,_,hψ⟩ :=
    BoundedGaps.PrimeNumberTheorem.exists_abs_chebyshevPsi_sub_natCast_le_exp_neg_sqrtLog
  obtain ⟨D,hD⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have hn : Tendsto (fun n : ℕ ↦ (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog := tendsto_log_atTop.comp hn
  have hsq := tendsto_sqrt_atTop.comp hlog
  have hdecay := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 c hc).comp hsq
  have h₁ : Tendsto (fun n : ℕ ↦ C * (log n * exp (-c * √(log n)))) atTop (𝓝 0) := by
    have H := hdecay.const_mul C
    rw [mul_zero] at H
    refine H.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp only [Function.comp_apply]
    rw [show (2:ℝ)=(2:ℕ) by norm_num,Real.rpow_natCast,Real.sq_sqrt (log_nonneg (by exact_mod_cast hn))]
  have h₂ : Tendsto (fun n : ℕ ↦ D*(log n / √(n:ℝ))) atTop (𝓝 0) := by
    have H := ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/2)).tendsto_div_nhds_zero.comp hn).const_mul D
    simpa only [Function.comp_apply,← Real.sqrt_eq_rpow,mul_zero] using H
  apply squeeze_zero_norm' _ (by simpa using h₁.add h₂)
  filter_upwards [eventually_ge_atTop (max N 2)] with n hn
  have hpos : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hL : 0≤log (n:ℝ) := log_nonneg (by exact_mod_cast (show 1≤n by omega))
  have hg := hψ n ((le_max_left _ _).trans hn)
  have hgap := hD (n:ℝ)
  have hbound : |Chebyshev.theta n-(n:ℝ)| ≤
      C*((n:ℝ)*exp (-c*√(log n))) + D*√(n:ℝ) := by
    calc
      _ ≤ |Chebyshev.psi n-n| + |Chebyshev.psi n-Chebyshev.theta n| := by
        simpa [abs_sub_comm,add_comm] using
          abs_sub_le (Chebyshev.theta n) (Chebyshev.psi n) (n:ℝ)
      _ ≤ _ := add_le_add hg (by rwa [abs_of_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi _))])
  rw [Real.norm_eq_abs,abs_div,abs_mul,abs_of_nonneg hL,abs_of_pos hpos]
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hbound hL) hpos.le).trans_eq
  have hS := Real.sq_sqrt hpos.le
  have hSp := Real.sqrt_pos.mpr hpos
  field_simp
  linear_combination D * log (n:ℝ) * hS

end RokickiConstant.External

#print axioms RokickiConstant.External.thresholdThetaLogSaving
