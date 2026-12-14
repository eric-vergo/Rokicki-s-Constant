/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.GapPrimeScale
import Mathlib.Analysis.Normed.Group.Tannery

/-! # The discounted all-prime tail has the full prime number theorem scale -/

open Filter Topology Real
namespace RokickiConstant.GapCarry
open ErdosTailOrbit

private theorem log_shift_bound {x y : ℝ} (hx : 0 < x) (hl : 1 ≤ log x)
    (hy : 0 ≤ y) (hx' : 1 ≤ x) : log (x+y) ≤ (y+1)*log x := by
  have h := log_le_sub_one_of_pos (show 0 < (x+y)/x by positivity)
  rw [log_div (by positivity) hx.ne', add_div, div_self hx.ne'] at h
  linarith [div_le_self hy hx', mul_le_mul_of_nonneg_left hl hy]

private theorem bound_summable :
    Summable (fun j : ℕ ↦ 2 * ((j : ℝ)+1)^2 / 2^(j+1)) := by
  have h := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 2 (r := 1/2) (by norm_num)
  refine (((summable_nat_add_iff 1).mpr h).mul_left 2).congr fun j ↦ ?_
  push_cast
  rw [div_pow, one_pow]
  ring

theorem primeTail_scale :
    Tendsto (fun n : ℕ ↦ primeTail n / (n * log n)) atTop (𝓝 1) := by
  let f := fun n j : ℕ ↦ (allPrime (n+j) : ℝ) / ((n : ℝ) * log n) / 2^(j+1)
  have hf (j : ℕ) : Tendsto (fun n ↦ f n j) atTop (𝓝 (1 / 2^(j+1))) := by
    have hm : Tendsto (fun n : ℕ ↦ ((n+j : ℕ) : ℝ) / n) atTop (𝓝 1) := by
      have h := (tendsto_const_nhds (x := (j : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop (R := ℝ))
      refine (show Tendsto (fun n : ℕ ↦ 1 + (j : ℝ)/n) atTop (𝓝 1)
        from by simpa using h.const_add 1).congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      rw [Nat.cast_add, add_div, div_self (by positivity)]
    exact (scale_transport prime_scale (tendsto_add_atTop_nat j) one_pos hm).div_const _
  have hb : ∀ᶠ n in atTop, ∀ j, ‖f n j‖ ≤ 2*((j : ℝ)+1)^2 / 2^(j+1) := by
    obtain ⟨K, hK⟩ := eventually_atTop.mp (prime_scale.eventually
      (gt_mem_nhds (by norm_num : (1 : ℝ) < 2)))
    filter_upwards [eventually_ge_atTop K, eventually_gt_atTop 1,
      (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
        (eventually_ge_atTop 1)] with n hn hn' hl
    intro j
    have hx : 1 < (n : ℝ) := by exact_mod_cast hn'
    have h₀ : 0 < (n : ℝ) := by linarith
    have h₁ := log_pos hx
    have h₂ : 0 < log ((n+j : ℕ) : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < n+j))
    have h := (div_lt_iff₀ (by positivity)).mp (hK (n+j) (by omega))
    unfold f
    rw [norm_of_nonneg (by positivity)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [div_le_iff₀ (by positivity)]
    refine h.le.trans ?_
    rw [Nat.cast_add]
    have hu : (n : ℝ) + j ≤ ((j : ℝ)+1)*n := by nlinarith
    refine (mul_le_mul_of_nonneg_left (mul_le_mul hu
      (log_shift_bound h₀ hl (Nat.cast_nonneg j) hx.le) (by simpa using h₂.le)
      (by positivity)) (by norm_num : (0 : ℝ) ≤ 2)).trans_eq ?_
    ring
  have ht := tendsto_tsum_of_dominated_convergence (f := f) bound_summable hf hb
  have hsum : HasSum (fun j : ℕ ↦ 1 / (2 : ℝ)^(j+1)) 1 := by
    convert hasSum_geometric_two' 1 using 1
    funext j
    rw [pow_succ]
    ring
  rw [hsum.tsum_eq] at ht
  refine ht.congr fun n ↦ ?_
  rw [primeTail, ← tsum_div_const]
  exact tsum_congr fun j ↦ by unfold f allPrime; ring

end RokickiConstant.GapCarry
