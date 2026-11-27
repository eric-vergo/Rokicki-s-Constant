/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import RokickiConstantPNT.DigitDensity
import RokickiConstant.General.ErrorRate

/-! # Unconditional error rates for the original constant -/

open Filter Finset Real Topology

namespace RokickiConstant.PNT

/-- The scaled truncation errors have limiting arithmetic mean one half. -/
theorem tendsto_rokickiError_mean :
    Tendsto (fun N : ℕ ↦ (∑ n ∈ range N, 2 ^ n *
      (rokickiConstant - oeisA362583 n / 2 ^ n)) / N) atTop (𝓝 (1 / 2)) := by
  simp only [two_pow_mul_rokickiConstant_sub_oeisA362583_div_two_pow]
  exact tendsto_sum_binaryTail_rokickiDigit_div tendsto_rokickiDigit_mean

/-- The exponential convergence rate of the actual binary prefixes. -/
theorem tendsto_rokickiError_rpow_inv :
    Tendsto (fun N : ℕ ↦ (rokickiConstant - oeisA362583 N / 2 ^ N) ^ ((N : ℝ)⁻¹))
      atTop (𝓝 (1 / 2)) :=
  tendsto_rokickiConstant_sub_oeisA362583_div_two_pow_rpow_inv tendsto_rokickiDigit_mean
    (by norm_num)

/-- Base-two log error divided by prefix length tends to minus one. -/
theorem tendsto_logb_rokickiError_div :
    Tendsto (fun N : ℕ ↦ logb 2 (rokickiConstant - oeisA362583 N / 2 ^ N) / N) atTop (𝓝 (-1)) :=
  tendsto_logb_rokickiConstant_sub_oeisA362583_div_two_pow_div tendsto_rokickiDigit_mean
    (by norm_num)

private theorem complement_mean :
    Tendsto (fun n : ℕ ↦ (∑ k ∈ range n, ((1 - rokickiDigit k : ℕ) : ℝ)) / n)
      atTop (𝓝 (1 / 2)) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_rokickiDigit_mean
  norm_num at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Nat.cast_sub (rokickiDigit_le_one _), Nat.cast_one, sum_sub_distrib,
    sum_const, card_range, nsmul_eq_mul, mul_one, sub_div, div_self (by positivity : (n : ℝ) ≠ 0)]

private theorem complement_tail (n : ℕ) :
    binaryTail (fun k ↦ 1 - rokickiDigit k) n = 1 - binaryTail rokickiDigit n := by
  have hg := hasSum_geometric_two' (1 : ℝ)
  have h := hg.sub (summable_binaryTail rokickiDigit_le_one n).hasSum
  unfold binaryTail
  rw [← h.tsum_eq]
  apply tsum_congr
  intro k
  simp only [Nat.cast_sub (rokickiDigit_le_one _), Nat.cast_one, sub_div,
    div_div, ← pow_succ']

/-- Every dyadic grid point eventually misses by more than `2 ^ (-(1 + ε) N)`.
Both digit densities enter, so this includes the upper endpoint as well as the lower prefix. -/
theorem eventually_lt_abs_rokickiConstant_sub_dyadic {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ a : ℤ,
      (1 / 2 : ℝ) ^ ((1 + ε) * N) < |rokickiConstant - a / 2 ^ N| := by
  have hlow := eventually_one_div_two_rpow_lt_rokickiConstant_sub_oeisA362583_div_two_pow
    tendsto_rokickiDigit_mean (by norm_num) hε
  have hhigh := eventually_one_div_two_rpow_lt_binaryTail_div_two_pow
    (d := fun n ↦ 1 - rokickiDigit n) (fun _ ↦ Nat.sub_le _ _) complement_mean (by norm_num) hε
  filter_upwards [hlow, hhigh] with N hL hU
  intro a
  have hden : (0 : ℝ) < 2 ^ N := by positivity
  by_cases ha : a ≤ (oeisA362583 N : ℤ)
  · apply hL.1.trans_le
    apply le_trans _ (le_abs_self _)
    gcongr
    exact_mod_cast ha
  · have ha' : (oeisA362583 N : ℤ) + 1 ≤ a := by omega
    have hgap : (1 - binaryTail rokickiDigit N) / 2 ^ N =
        ((oeisA362583 N : ℝ) + 1) / 2 ^ N - rokickiConstant := by
      have he := two_pow_mul_rokickiConstant_sub_oeisA362583_div_two_pow N
      field_simp at he ⊢
      linarith
    rw [complement_tail, hgap] at hU
    apply hU.trans_le
    rw [abs_sub_comm]
    apply le_trans _ (le_abs_self _)
    gcongr
    exact_mod_cast ha'

end RokickiConstant.PNT
