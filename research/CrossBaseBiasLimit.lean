/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseBias

/-! # Monotonicity and convergence of the distinct-failure bias -/

open Filter Real Topology

namespace RokickiConstant.CrossBase

private noncomputable abbrev E := 2 * rokickiConstant - 1

private theorem boundary_bounds {b : ℕ} (hb : 4 ≤ b) :
    (E - 1 / b) / (b - 2 : ℝ) ≤ distinctFailureBias b - E ∧
      distinctFailureBias b - E ≤ E / (b - 2 : ℝ) := by
  have hb' : (4 : ℝ) ≤ b := by exact_mod_cast hb
  have h := expansionTail_succ (b := b) (by omega) (fun j ↦ (rokickiDigit_le_one j).trans_lt (by omega : 1 < b))
  have h₀ := h 0
  have h₁ := h 1
  have hd₀ : rokickiDigit 0 = 1 := by norm_num [rokickiDigit, Nat.nth_prime_one_eq_three]
  have hd₁ : rokickiDigit 1 = 0 := by norm_num [rokickiDigit, Nat.nth_prime_two_eq_five]
  rw [hd₀, expansionTail_zero, Nat.cast_one] at h₀
  change expansionTail b rokickiDigit 1 = (b : ℝ) * rokickiConstantBase b - 1 at h₀
  norm_num [hd₁] at h₁
  have hy := (expansionTail_mem_Icc (b := b) (by omega)
    (fun j ↦ (rokickiDigit_le_one j).trans_lt (by omega : 1 < b)) 1).1
  have hz := sub_one_mul_expansionTail_le_one (b := b) (by omega) rokickiDigit_le_one 2
  let V := ((b : ℝ) - 1) * expansionTail b rokickiDigit 1
  have hV : 0 ≤ V := mul_nonneg (by linarith) hy
  have hV' : V ≤ 1 / b := (le_div_iff₀ (by linarith : (0 : ℝ) < b)).mpr (by
    dsimp [V]; rw [h₁] at hz; linarith only [hz])
  have he : distinctFailureBias b - E = (E - V) / (b - 2 : ℝ) := by
    unfold distinctFailureBias
    dsimp [V,E]
    rw [h₀]
    field_simp [show (b : ℝ) - 2 ≠ 0 by linarith]
    ring
  rw [he]
  constructor <;> apply div_le_div_of_nonneg_right _ (by linarith) <;> linarith

/-- Doubling any integer radix at least four strictly lowers the bias. -/
theorem distinctFailureBias_double_lt {b : ℕ} (hb : 4 ≤ b) :
    distinctFailureBias (2 * b) < distinctFailureBias b := by
  have h₁ := (boundary_bounds hb).1
  have h₂ := (boundary_bounds (b := 2 * b) (by omega)).2
  have hE : (3 : ℝ) / 8 < E := three_eighths_lt_binary_bias
  have hb' : (4 : ℝ) ≤ b := by exact_mod_cast hb
  push_cast at h₂
  have hsep : E / (2 * b - 2 : ℝ) < (E - 1 / b) / (b - 2 : ℝ) := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    field_simp [show (0 : ℝ) < b by linarith]
    nlinarith [mul_pos (sub_pos.mpr hE) (sq_pos_of_pos (by linarith : (0 : ℝ) < b)),
      mul_nonneg (sub_nonneg.mpr hb') (show 0 ≤ 3 * (b : ℝ) - 4 by linarith)]
  linarith

private theorem pow_four_le {k : ℕ} (hk : 2 ≤ k) : 4 ≤ 2 ^ k :=
  Nat.pow_le_pow_right (by decide : 0 < 2) hk

/-- The limiting bias is twice the original Rokicki constant minus one. -/
theorem tendsto_distinctFailureBias :
    Tendsto (fun k : ℕ ↦ distinctFailureBias (2 ^ k)) atTop (𝓝 E) := by
  apply tendsto_sub_nhds_zero_iff.mp
  have hp := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  have hlim : Tendsto (fun k : ℕ ↦ E / ((2 : ℝ) ^ k - 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (by
      simpa [sub_eq_add_neg] using (tendsto_atTop_add_const_right atTop (-2 : ℝ) hp))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · filter_upwards [eventually_ge_atTop 2] with k hk
    have h := (boundary_bounds (pow_four_le hk)).1
    have hb : (4 : ℝ) ≤ (2 ^ k : ℕ) := by exact_mod_cast pow_four_le hk
    have h' : 1 / ((2 ^ k : ℕ) : ℝ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hb
    exact le_trans (div_nonneg (by linarith [three_eighths_lt_binary_bias] : 0 ≤ E - _) (by linarith)) h
  · filter_upwards [eventually_ge_atTop 2] with k hk
    simpa using (boundary_bounds (pow_four_le hk)).2

/-- The bias sequence lies below one half from its first term onward. -/
theorem distinctFailureBias_lt_half {k : ℕ} (hk : 2 ≤ k) :
    distinctFailureBias (2 ^ k) < 1 / 2 := by
  induction k, hk using Nat.le_induction with
  | base => exact lt_of_le_of_lt distinctFailureQuarticInterval_proof.2 (by norm_num)
  | succ k hk ih =>
    rw [pow_succ, Nat.mul_comm]
    exact (distinctFailureBias_double_lt (pow_four_le hk)).trans ih

/-- The signed-dyadic irrationality theorem supplies the arithmetic part of the bias law. -/
theorem distinctFailureBiasLaw_of_signedDyadic (h : signedDyadicIrrationality) :
    distinctFailureBiasLaw := by
  refine ⟨?_, tendsto_distinctFailureBias⟩
  intro k hk
  have hb := pow_four_le hk
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hi := (h (l+1) 0 l 1 hk (by decide)).2
  simp only [pow_zero, one_mul, Nat.cast_one] at hi
  let q : ℚ := 2 * ((2 : ℚ) ^ (l+1) - 1) / ((2 : ℚ) ^ (l+1) - 2)
  have hp : (4 : ℚ) ≤ 2 ^ (l+1) := by exact_mod_cast hb
  have hq : q ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) (by linarith)) (by linarith)
  have hir := hi.ratCast_mul hq
  refine ⟨?_, ?_, distinctFailureBias_lt_half hk⟩
  · unfold distinctFailureBias
    convert hir using 1
    dsimp [q]
    push_cast
    rw [pow_succ (2 : ℝ) l]
    ring
  · rw [pow_succ 2 (l+1), Nat.mul_comm]
    exact distinctFailureBias_double_lt hb

end RokickiConstant.CrossBase
