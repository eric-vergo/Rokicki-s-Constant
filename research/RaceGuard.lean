/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PrimeStripHeight
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Elementary control of the number of translates in a prime shell -/

open Filter Real
namespace RokickiConstant.GapWords

private theorem guard_le : ∀ᶠ N : ℕ in atTop, oddPrime N ≤ 32 * N * (Nat.log 2 N + 1) := by
  filter_upwards [eventually_ge_atTop 4] with N hN
  let j := Nat.log 2 N + 1
  have hj : 2 ≤ j := Nat.le_succ_of_le
    ((Nat.le_log_iff_pow_le (by decide) (by omega : N ≠ 0)).2 hN)
  have hn : N < 2 ^ j := Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
  have hm : 2 ^ j ≤ 2 * N := by
    rw [show j = Nat.log 2 N + 1 from rfl, pow_succ', Nat.mul_le_mul_left_iff (by decide)]
    exact Nat.pow_log_le_self _ (by omega)
  refine (oddPrime_strictMono.monotone (by omega : N ≤ 2 ^ j + 2 * j)).trans
    ((oddPrime_guard_le j hj).trans ?_)
  exact Nat.mul_le_mul_right _ (by omega)

theorem shellPrime_le :
    ∀ᶠ n : ℕ in atTop, (oddPrime (2*n) : ℝ) ≤ (192 / log 2) * n * log n := by
  have ht : Tendsto (fun n : ℕ ↦ 2*n) atTop atTop := by
    exact tendsto_atTop_mono (fun n ↦ by dsimp; omega) tendsto_id
  filter_upwards [ht.eventually guard_le, eventually_ge_atTop 2] with n hn h
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast h
  have hp : (0 : ℝ) < n := by linarith
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hl' : log 2 ≤ log n := log_le_log (by norm_num) hn'
  have hh := natLog_le_logb (2*n) 2
  rw [logb, Nat.cast_mul, Nat.cast_ofNat, log_mul (by norm_num) hp.ne'] at hh
  have hj : (Nat.log 2 (2*n) : ℝ) + 1 ≤ 3 * log n / log 2 := by
    rw [le_div_iff₀ hl]
    linarith [(le_div_iff₀ hl).mp hh]
  refine (Nat.cast_le.mpr hn).trans ?_
  push_cast
  refine (mul_le_mul_of_nonneg_left hj (by positivity)).trans ?_
  exact le_of_eq (by ring)

theorem eventually_log_le_exp_sqrt (C b : ℝ) (hb : 0 < b) :
    ∀ᶠ n : ℕ in atTop, C * log n ≤ exp (b * sqrt (log n)) := by
  have ht := (tendsto_exp_mul_div_rpow_atTop 2 b hb).comp
    (tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  filter_upwards [ht.eventually_ge_atTop C, eventually_ge_atTop 2] with n hn h
  have hl : 0 < log n := log_pos (by exact_mod_cast (show 1 < n from h))
  change C ≤ exp (b * sqrt (log n)) / (sqrt (log n)) ^ (2 : ℝ) at hn
  rw [show (2 : ℝ) = (2 : ℕ) by norm_num, rpow_natCast, sq_sqrt hl.le] at hn
  exact (le_div_iff₀ hl).mp hn

end RokickiConstant.GapWords
