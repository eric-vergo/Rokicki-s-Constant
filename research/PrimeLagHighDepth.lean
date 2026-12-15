/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagHighPrimeTargets
import research.PrimeLagBandDepth

/-! # One common cutoff for every rank lag and all 2r shifted factors -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Band.High

open scoped Topology
variable {r : ℕ}

theorem level_pow (hr : 2 ≤ r) (n : ℕ) : (level r n ^ 42)^(2*r) ≤ cutoff n := by
  apply Nat.le_floor
  rw [← pow_mul,Nat.cast_pow]
  have hp : 0 < (r:ℝ) := by positivity
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _)
    (Nat.floor_le (by positivity : 0 ≤ (n:ℝ)^((1:ℝ)/(252*r)))) _).trans_eq ?_
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  congr 1
  push_cast
  field_simp
  ring

private theorem exponents (hr : 2 ≤ r) :
    0 < (1:ℝ)/(504*r) ∧ 1/(504*(r:ℝ)) < 1/(252*r) ∧ 1/(252*(r:ℝ)) < 1 := by
  have hp : 2 ≤ (r:ℝ) := by exact_mod_cast hr
  have h : 0 < (r:ℝ) := by positivity
  exact ⟨by positivity,one_div_lt_one_div_of_lt (by positivity) (by linarith),
    (div_lt_one (by positivity)).mpr (by linarith)⟩

theorem level_top (hr : 2 ≤ r) : Tendsto (level r) atTop atTop :=
  tendsto_nat_floor_atTop.comp
    ((tendsto_rpow_atTop ((exponents hr).1.trans (exponents hr).2.1)).comp
      tendsto_natCast_atTop_atTop)

theorem level_ratio (hr : 2 ≤ r) :
    Tendsto (fun n : ℕ ↦ log (level r n) / log n) atTop (𝓝 (1/(252*(r:ℝ)))) := by
  have ht := tendsto_nat_floor_div_atTop.comp
    ((tendsto_rpow_atTop ((exponents hr).1.trans (exponents hr).2.1)).comp
      tendsto_natCast_atTop_atTop)
  have hh := ((ht.log one_ne_zero).div_atTop log_top).add_const (1/(252*(r:ℝ)))
  rw [zero_add] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop 1,(level_top hr).eventually_gt_atTop 0] with n hn hy
  have hl := log_pos (show 1 < (n:ℝ) by exact_mod_cast hn)
  change log ((level r n:ℝ)/(n:ℝ)^((1:ℝ)/(252*r))) / log n + 1/(252*(r:ℝ)) = _
  rw [log_div (by positivity) (by positivity),log_rpow (by positivity)]
  field_simp
  ring

theorem levelLaw_proof (hr : 2 ≤ r) : levelLaw r := by
  filter_upwards [(level_top hr).eventually_ge_atTop 2,eventually_gt_atTop 1,
    (level_ratio hr).eventually_const_le (exponents hr).2.1,
    (level_ratio hr).eventually_le_const (exponents hr).2.2] with n hy hn hl hu
  have hp := log_pos (show 1 < (n:ℝ) by exact_mod_cast hn)
  exact ⟨hy,level_pow hr n,(le_div_iff₀ hp).mp hl,(div_le_one hp).mp hu⟩

theorem short_level (hr : 2 ≤ r) (n : ℕ) : level r n ≤ n := by
  have hp := (exponents hr).1.trans (exponents hr).2.1
  unfold level
  rcases Nat.eq_zero_or_pos n with h|h
  · rw [h,Nat.cast_zero,Real.zero_rpow hp.ne',Nat.floor_zero]
  exact Nat.floor_le_of_le (by
    exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast h : 1 ≤ (n:ℝ))
      (exponents hr).2.2.le).trans_eq (Real.rpow_one _))

theorem level_euler (hr : 2 ≤ r) :
    ∀ᶠ n : ℕ in atTop, euler (allPrimes (level r n)) ≤ (log n)^2 := by
  obtain ⟨M,hM,hm⟩ := primeTestMassLaw_proof
  filter_upwards [levelLaw_proof hr,log_top.eventually_ge_atTop M] with n hy hl
  rw [euler_formula all_prime,sq]
  exact (hm _ hy.1).2.trans (mul_le_mul hl hy.2.2.2
    (log_nonneg (by exact_mod_cast (show 1 ≤ level r n by have := hy.1; omega))) (hM.le.trans hl))

end RokickiConstant.MarkedMoments.Lag.Band.High
#print axioms RokickiConstant.MarkedMoments.Lag.Band.High.levelLaw_proof
