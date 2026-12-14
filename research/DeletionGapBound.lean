/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.DeletionHeightGap

/-! # A uniform polynomial lower bound from a lacunary sequence of comparisons -/

open Filter Topology
namespace RokickiConstant.SparseDeletion

theorem gap_bound {d : ℕ} (hd : 0 < d) (B : ℕ) (C : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∃ k,
      C * (H : ℝ)^d * 2^(B * scaleIndex k) *
        (1 / (H : ℝ)^(B*(2*d)+2*d) + 1 / 2^scaleIndex (k+1)) < 1 := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((pairSlot_rapid.2 (2*B)).and
    ((tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num)).eventually
      (eventually_gt_atTop ((2*C)^2))))
  filter_upwards [gap_choice hd N, eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (2*C))] with H hu hH hH'
  obtain ⟨k, hk, hl, hr⟩ := hu
  obtain ⟨hg, ht⟩ := hN k hk
  have hp : 0 < (H : ℝ) := by positivity
  have h1 : 1 ≤ (H : ℝ) := by exact_mod_cast hH
  have hl' : 2*C * (H : ℝ)^d * 2^(B*scaleIndex k) < (H : ℝ)^(B*(2*d)+2*d) := by
    have hlt : 2*C < (H : ℝ)^d := hH'.trans_le (le_self_pow₀ h1 hd.ne')
    rw [mul_comm B (scaleIndex k), pow_mul]
    refine (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hlt (by positivity))
      (by positivity)).trans_le ?_
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hl B)
      (by positivity)).trans_eq ?_
    rw [← pow_mul, ← pow_add, ← pow_add]
    congr 1
    ring
  have hr' : 2*C * (H : ℝ)^d * 2^(B*scaleIndex k) < 2^scaleIndex (k+1) := by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm d 2]
    refine (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right ht (by positivity))
      (by positivity)).trans_le ?_
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr (by positivity))
      (by positivity)).trans ?_
    rw [← pow_add, ← pow_add, ← pow_mul]
    apply pow_le_pow_right₀ (by norm_num)
    unfold scaleIndex
    nlinarith
  refine ⟨k, ?_⟩
  rw [mul_add, ← mul_div_assoc, ← mul_div_assoc, mul_one]
  have hleft := (div_lt_div_iff₀ (by positivity : (0 : ℝ) < H^(B*(2*d)+2*d))
    (by norm_num : (0 : ℝ) < 2)).mpr (show C * (H : ℝ)^d * 2^(B*scaleIndex k) * 2 <
      1 * (H : ℝ)^(B*(2*d)+2*d) by linarith)
  have hright := (div_lt_div_iff₀ (by positivity : (0 : ℝ) < 2^scaleIndex (k+1))
    (by norm_num : (0 : ℝ) < 2)).mpr (show C * (H : ℝ)^d * 2^(B*scaleIndex k) * 2 <
      1 * 2^scaleIndex (k+1) by linarith)
  linarith

end RokickiConstant.SparseDeletion
