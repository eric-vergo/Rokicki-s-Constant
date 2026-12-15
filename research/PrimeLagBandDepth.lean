/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagBandError

/-! # A single prime cutoff for every lag in the shell -/

open Real Filter Topology
namespace RokickiConstant.MarkedMoments.Lag.Band

theorem depth_pow (n : ℕ) : (depth n ^ 42)^4 ≤ cutoff n := by
  apply Nat.le_floor
  rw [← pow_mul,Nat.cast_pow]
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) _).trans_eq ?_
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  norm_num

theorem depth_top : Tendsto depth atTop atTop :=
  tendsto_nat_floor_atTop.comp
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/504)).comp tendsto_natCast_atTop_atTop)

theorem depth_ratio :
    Tendsto (fun n : ℕ ↦ log (depth n) / log n) atTop (𝓝 (1/504)) := by
  have ht := tendsto_nat_floor_div_atTop.comp
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/504)).comp tendsto_natCast_atTop_atTop)
  have hh := ((ht.log one_ne_zero).div_atTop log_top).add_const (1/504)
  rw [zero_add] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop 1,depth_top.eventually_gt_atTop 0] with n hn hr
  have hl := log_pos (show 1 < (n:ℝ) by exact_mod_cast hn)
  change log ((depth n:ℝ)/(n:ℝ)^((1:ℝ)/504)) / log n + 1/504 = _
  rw [log_div (by positivity) (by positivity),log_rpow (by positivity)]
  field_simp
  ring

theorem depthLaw_proof : depthLaw := by
  filter_upwards [depth_top.eventually_ge_atTop 2,eventually_gt_atTop 1,
    depth_ratio.eventually_const_le (by norm_num : (1:ℝ)/1008 < 1/504),
    depth_ratio.eventually_le_const (by norm_num : (1:ℝ)/504 < 1)] with n hy hn hl hu
  have hp := log_pos (show 1 < (n:ℝ) by exact_mod_cast hn)
  exact ⟨hy,depth_pow n,by linarith only [(le_div_iff₀ hp).mp hl],(div_le_one hp).mp hu⟩

theorem short_depth (n : ℕ) : depth n ≤ n := by
  unfold depth
  rcases Nat.eq_zero_or_pos n with h|h
  · simp [h,Real.zero_rpow]
  exact Nat.floor_le_of_le (by
    exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast h : 1 ≤ (n:ℝ))
      (by norm_num : (1:ℝ)/504 ≤ 1)).trans_eq (Real.rpow_one _))

theorem shell_start (n : ℕ) : n < oddPrime n := by
  have := Nat.add_two_le_nth_prime (n+1)
  unfold oddPrime
  omega

theorem small_euler :
    ∀ᶠ n : ℕ in atTop, euler (allPrimes (depth n)) ≤ (log n)^2 := by
  obtain ⟨M,hM,hm⟩ := primeTestMassLaw_proof
  filter_upwards [depthLaw_proof,log_top.eventually_ge_atTop M] with n hy hl
  rw [euler_formula all_prime,sq]
  exact (hm _ hy.1).2.trans (mul_le_mul hl hy.2.2.2
    (log_nonneg (by exact_mod_cast (show 1 ≤ depth n by have := hy.1; omega))) (hM.le.trans hl))

end RokickiConstant.MarkedMoments.Lag.Band
#print axioms RokickiConstant.MarkedMoments.Lag.Band.depthLaw_proof
