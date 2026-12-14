/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.ShellExcursionTargets
import RokickiConstantPNT.Errors

/-! # Comparing the scales of a denominator and its dyadic and odd factors -/

open Filter Real
namespace RokickiConstant.Stammer

theorem eventually_no_dyadic :
    ∀ᶠ n : ℕ in atTop, ∀ a : ℤ,
      1 / ((2 : ℝ)^n) ^ 2 < |rokickiConstant - (a : ℝ) / 2^n| := by
  filter_upwards [PNT.eventually_lt_abs_rokickiConstant_sub_dyadic
    (by norm_num : (0 : ℝ) < 1)] with n hn a
  have he : (1 + 1 : ℝ) * n = ((n * 2 : ℕ) : ℝ) := by push_cast; ring
  specialize hn a
  rwa [he, rpow_natCast, pow_mul, one_div, inv_pow, inv_pow, ← one_div] at hn

theorem factor_scale {D t : ℕ} (hD : 1 < D) (ht : 2 ≤ t) (he : D ≤ 2 ^ t * t) :
    sqrt (log (log D)) ≤ 2 * sqrt (log t) := by
  have ht' : (2 : ℝ) ≤ t := by exact_mod_cast ht
  have hl : log D ≤ (t : ℝ) ^ 2 := by
    have hu := log_le_log (by exact_mod_cast (by omega : 0 < D) : (0 : ℝ) < D)
      (show (D : ℝ) ≤ (2 : ℝ)^t * t by exact_mod_cast he)
    rw [log_mul (by positivity) (by positivity), log_pow] at hu
    have h₂ : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg t),
      log_le_sub_one_of_pos (by linarith : (0 : ℝ) < t)]
  have hu := log_le_log (log_pos (by exact_mod_cast hD)) hl
  rw [log_pow, Nat.cast_ofNat] at hu
  have hlog : 0 ≤ log t := log_nonneg (by linarith)
  refine (sqrt_le_sqrt (hu.trans (by linarith : 2 * log t ≤ 4 * log t))).trans_eq ?_
  rw [sqrt_mul (by norm_num), show sqrt 4 = 2 by
    nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 4), sqrt_nonneg 4]]

theorem large_factor {K n q D : ℕ} (hD : 2 ^ K * K < D) (hf : 2 ^ n * q = D) :
    K ≤ max n q := by
  by_contra! h
  have he : 2 ^ n * q ≤ 2 ^ K * K := Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide) (by omega)) (by omega)
  omega

end RokickiConstant.Stammer
