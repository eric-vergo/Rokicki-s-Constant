/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagBandDepth

/-! # Arbitrarily small logarithmic error for up to four shifted tests -/

open Finset Filter Topology Real
namespace RokickiConstant.MarkedMoments.Lag.Band

private theorem residual_rate {W : ℕ → ℝ}
    (hs : ∀ j : ℕ, Tendsto (fun n : ℕ ↦ (log n)^j * W n / n) atTop (𝓝 0))
    (A j : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      (log n)^j * (W n + 2*(log n)^A * (n:ℝ)^((1:ℝ)/3)) ≤ n := by
  have h := (hs j).add ((log_power_ratio (j+A) (by norm_num : (0:ℝ)<2/3)).const_mul 2)
  rw [mul_zero,add_zero] at h
  filter_upwards [h.eventually_le_const zero_lt_one,eventually_gt_atTop 0] with n he hn
  have h₁ : (n:ℝ)^((1:ℝ)/3) * (n:ℝ)^((2:ℝ)/3) = n := by
    rw [← Real.rpow_add (by positivity : 0 < (n:ℝ)),show (1:ℝ)/3+2/3=1 by norm_num,
      Real.rpow_one]
  rw [← div_le_one (by positivity : 0 < (n:ℝ)),mul_add,add_div]
  rw [pow_add] at he
  refine le_trans (le_of_eq ?_) he
  congr 1
  field_simp
  rw [mul_assoc, h₁]

theorem anchorRate_of_error {k : ℕ} (hk : k ≤ 4) (hv : powerError k) : anchorRate k := by
  obtain ⟨W,hw,hs⟩ := hv
  intro A j
  filter_upwards [hw,depthLaw_proof,small_euler,residual_rate hs A (j+2*k),
    log_top.eventually_ge_atTop 1,eventually_gt_atTop 0,log_power_le A]
    with n he hy hc hr hl hn hu H hH a ha right Y Z
  obtain ⟨E,hE,hv,hW⟩ := he
  have hq := (Nat.pow_le_pow_right (pow_pos (zero_lt_two.trans_le hy.1) 42) hk).trans hy.2.1
  have ht := (cutoff_small hn).trans_lt (shell_start n)
  have hh : H ≤ oddPrime n :=
    le_trans (by exact_mod_cast hH.trans hu : H ≤ n) (shell_start n).le
  have ht' := compare_anchors hy.1 hq ht hh E hE hv a ha right
  rw [interval_count] at ht'
  have hR : ((depth n:ℝ)^42)^k ≤ (n:ℝ)^((1:ℝ)/3) := by
    exact le_trans (by exact_mod_cast hq : ((depth n:ℝ)^42)^k ≤ cutoff n)
      (Nat.floor_le (by positivity))
  have h₁ := (euler_pos (B := allPrimes (depth n)) all_prime).le
  have h₂ : 0 ≤ log n := zero_le_one.trans hl
  have h₃ := (sum_nonneg (s := squarefreeRange (cutoff n)) fun m _ ↦
    mul_nonneg (pow_nonneg (Nat.cast_nonneg (α := ℝ) (divisorsCount m)) k) (hE m))
  rw [pow_add,pow_mul,mul_assoc] at hr
  refine (mul_le_mul_of_nonneg_left ht' (pow_nonneg h₂ j)).trans (le_trans ?_ hr)
  gcongr

theorem anchorRate_of_progressions (hb : lagProgressions) {k : ℕ} (hk : k ≤ 4) :
    anchorRate k :=
  anchorRate_of_error hk (powerError_of_progressions hb k)

end RokickiConstant.MarkedMoments.Lag.Band
#print axioms RokickiConstant.MarkedMoments.Lag.Band.anchorRate_of_progressions
