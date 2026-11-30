/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.GrowingThresholdTargets

/-! # From uniform local prime counts to a growing decoded prefix -/

open Filter Real
namespace RokickiConstant.ErdosPrimeSeries

/-- The uniform square-root exponential bin estimate supplies actual decoded bit positions. -/
theorem subexponentialThresholdDecoding_of_bins
    (hbin : ∃ d : ℝ, 0 < d ∧ ∀ᶠ k : ℕ in atTop, ∀ j : ℕ, 1 ≤ j →
      (j : ℝ) ≤ 4 * exp (d * sqrt k) →
      k+4 ≤ ((j+1)*2^k).primeCounting - (j*2^k).primeCounting) :
    subexponentialThresholdDecoding := by
  obtain ⟨d,hd,hb⟩ := hbin
  let c := min d (log 2)
  have hc : 0 < c := lt_min hd (log_pos one_lt_two)
  refine ⟨c,hc,?_⟩
  filter_upwards [hb,eventually_decodesThrough_of_bin_counts,eventually_ge_atTop 1] with k hk hdg hk1
  intro h hh
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk1
  have hs : sqrt (k:ℝ) ≤ k := by nlinarith [sq_sqrt (show (0:ℝ) ≤ k by positivity)]
  have hlog : exp (c * sqrt k) ≤ (2:ℝ)^k := by
    calc
      _ ≤ exp (log 2 * (k:ℝ)) := exp_monotone
        (mul_le_mul (min_le_right _ _) hs (sqrt_nonneg _) (log_nonneg (by norm_num)))
      _ = _ := by rw [mul_comm, Real.exp_nat_mul, exp_log (by norm_num : (0:ℝ)<2)]
  apply hdg h (by exact_mod_cast hh.trans hlog)
  intro j hj
  apply hk (j+1) (by omega)
  have ha : exp (c * sqrt k) ≤ exp (d * sqrt k) :=
    exp_monotone (mul_le_mul_of_nonneg_right (min_le_left _ _) (sqrt_nonneg _))
  have h1 : 1 ≤ exp (d * sqrt k) := Real.one_le_exp (by positivity)
  push_cast
  have hj' : (j:ℝ) ≤ h := by exact_mod_cast hj
  linarith

end RokickiConstant.ErdosPrimeSeries
