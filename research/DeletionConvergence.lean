/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.DeletionBaseline

/-! # Rate of agreement through the next chosen pair -/

open Filter Topology Real Finset
namespace RokickiConstant.SparseDeletion

theorem finite_error (k : ℕ) :
    |finiteValue k - primeReading baseline| ≤ 1 / 2 ^ pairSlot (k + 1) := by
  let m := pairSlot (k + 1)
  let d := rokickiDigit ∘ baseline
  have hd (i) : d i ≤ 1 := rokickiDigit_le_one _
  have hs : ∑ i ∈ range m, finiteDigits k (0 + i) * 2 ^ (m - 1 - i) =
      ∑ i ∈ range m, d (0 + i) * 2 ^ (m - 1 - i) := by
    refine sum_congr rfl fun i hi ↦ ?_
    rw [zero_add, finite_agree k i (mem_range.mp hi)]
    rfl
  change |binaryTail (finiteDigits k) 0 - binaryTail d 0| ≤ 1 / 2 ^ m
  rw [le_div_iff₀ (by positivity), mul_comm, ← abs_of_pos (by positivity : (0 : ℝ) < 2 ^ m),
    ← abs_mul, mul_sub, two_pow_mul_binaryTail (finite_bit k), two_pow_mul_binaryTail hd, hs,
    add_sub_add_left_eq_sub, abs_le]
  have h := binaryTail_mem_Icc (finite_bit k) (0 + m)
  have h' := binaryTail_mem_Icc hd (0 + m)
  constructor <;> linarith [h.1, h.2, h'.1, h'.2]

theorem finite_fast (D : ℕ) :
    Tendsto (fun k ↦ (2 : ℝ) ^ (D * (pairSlot k + 1)) *
      (finiteValue k - primeReading baseline)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num))
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [pairSlot_rapid.2 D] with k hk
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ _)]
  refine (mul_le_mul_of_nonneg_left (finite_error k) (by positivity)).trans ?_
  rw [inv_pow, ← one_div, ← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity)
    (by positivity), one_mul, ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) hk

end RokickiConstant.SparseDeletion
