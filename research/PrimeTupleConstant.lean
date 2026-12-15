/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeTupleVariableTargets

/-! # Cost of the small-prime modulus at variable tuple dimension -/

open Real
namespace RokickiConstant.PrimeTupleSelberg

theorem variable_modulus {r : ℕ} (hr : 0 < r) :
    log (Nat.factorial (2*r^2+r^4):ℝ) ≤ 21*(r:ℝ)^5 := by
  let B := 2*r^2+r^4
  have hr' : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have hb : 0 < B := by unfold B; positivity
  have hb' : (B:ℝ) ≤ 3*(r:ℝ)^4 := by
    unfold B
    push_cast
    linarith only [pow_le_pow_right₀ hr' (show 2 ≤ (4:ℕ) by decide)]
  have ht := log_le_log (Nat.cast_pos.mpr (Nat.factorial_pos B))
    (Nat.cast_le.mpr (Nat.factorial_le_pow B) : (B.factorial:ℝ) ≤ ↑(B^B))
  rw [Nat.cast_pow,log_pow] at ht
  have hl : log B ≤ 7*(r:ℝ) := by
    refine (log_le_log (by positivity) hb').trans ?_
    rw [log_mul (by positivity) (by positivity),log_pow]
    norm_num
    linarith only [hr',log_le_sub_one_of_pos (show 0 < (3:ℝ) by norm_num),
      log_le_sub_one_of_pos (show 0 < (r:ℝ) by positivity)]
  refine ht.trans ((mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)).trans
    ((mul_le_mul_of_nonneg_right hb' (by positivity : 0 ≤ 7*(r:ℝ))).trans_eq ?_))
  ring

end RokickiConstant.PrimeTupleSelberg
