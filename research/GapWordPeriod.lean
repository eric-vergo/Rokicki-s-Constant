/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapRankScale

/-! # Subpower cost of the phase tag -/

open Filter Real
namespace RokickiConstant.GapCarry

theorem rankPeriod_subpower {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, (rankPeriod N:ℝ) ≤ (log N)^δ := by
  have ht : Tendsto (Nat.log 2) atTop atTop := by
    refine tendsto_atTop.2 fun i ↦ ?_
    filter_upwards [eventually_ge_atTop (2^i)] with N hn
    exact Nat.le_log_of_pow_le (by decide) hn
  have hp := (tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : (1:ℝ) < 2))
  have hl := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  filter_upwards [(ht.comp ht).eventually_ge_atTop 1,
    (hp.comp (ht.comp (ht.comp ht))).eventually_le_const (show 0 < δ/2 by positivity),
    hl.eventually_ge_atTop (1/log 2),eventually_gt_atTop 1] with N ha hb hc hn
  let m := Nat.log 2 N
  let n := Nat.log 2 m
  let k := Nat.log 2 n
  have hx := log_pos (show 1 < (N:ℝ) by exact_mod_cast hn)
  have hm : 0 < m := Nat.log_pos_iff.mpr ⟨hn,by decide⟩
  change 1 ≤ n at ha
  change (k:ℝ)^2 / 2^k ≤ δ/2 at hb
  change 1/log 2 ≤ log N at hc
  have hu : (2:ℝ)^(2^k:ℕ) ≤ (log N)^2 := by
    have hv : (2:ℝ)^(2^k:ℕ) ≤ m := by
      exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2)
        (Nat.pow_log_le_self 2 (show n ≠ 0 by omega))).trans (Nat.pow_log_le_self 2 hm.ne')
    have hw : (2:ℝ)^m ≤ N := by exact_mod_cast Nat.pow_log_le_self 2 (by omega : N ≠ 0)
    have h := log_le_log (by positivity) hw
    rw [log_pow] at h
    rw [sq]
    exact hv.trans (((le_div_iff₀ h₂).mpr h).trans
      (by simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hc hx.le))
  have hv := log_le_log (by positivity) hu
  rw [log_pow,log_pow] at hv
  push_cast at hv
  have hw : (rankPeriod N:ℝ) ≤ 2^(k^2) := by
    have hk : k ≤ 2^k := (Nat.lt_pow_self (by decide : 1 < 2)).le
    rw [sq, pow_mul]
    exact_mod_cast k.factorial_le_pow.trans (Nat.pow_le_pow_left hk k)
  refine hw.trans ((log_le_log_iff (by positivity) (by positivity)).mp ?_)
  rw [log_pow, log_rpow hx]
  push_cast
  have hv' := mul_le_mul_of_nonneg_left hv hδ.le
  have hb' := mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mp hb) h₂.le
  linarith only [hv',hb']

end RokickiConstant.GapCarry
