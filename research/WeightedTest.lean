/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.WeightedResidual

/-! # Translating the error and odd-part budgets into the two-sided test -/

open Filter Real
namespace RokickiConstant.MixedPower

private theorem residual_small {D : ℕ} {a : ℤ} {ε : ℝ} (hd : 0 < D)
    (he : |rokickiConstant - (a : ℝ) / D| ≤ 1 / (D : ℝ) ^ (1 + ε)) :
    |D * rokickiConstant - a| ≤ 1 / (D : ℝ) ^ ε := by
  have hd' : 0 < (D:ℝ) := by positivity
  rw [sub_div' hd'.ne', mul_comm rokickiConstant, abs_div, abs_of_pos hd',
    div_le_iff₀ hd', rpow_add hd', rpow_one] at he
  convert he using 1
  field_simp

private theorem numerator_range {D : ℕ} {a : ℤ} (ha : a ≠ 0)
    (he : |D * rokickiConstant - a| < 1) : 1 ≤ a ∧ a ≤ D := by
  obtain ⟨hl,hu⟩ := abs_lt.mp he
  have ht : (0:ℝ) ≤ D * rokickiConstant :=
    mul_nonneg (Nat.cast_nonneg D) rokickiConstant_mem_Icc.1
  have hs : (D:ℝ) * rokickiConstant ≤ D :=
    mul_le_of_le_one_right (Nat.cast_nonneg D) rokickiConstant_mem_Icc.2
  have h₀ : -1 < a := by exact_mod_cast (show (-1:ℝ) < a by linarith)
  have h₁ : a < (D:ℤ) + 1 := by exact_mod_cast (show (a:ℝ) < D + 1 by linarith)
  omega

theorem weightedTest_of_lower (h : weightedLowerLaw) : weightedTestLaw := by
  rintro ⟨ε,η,hε,hη,hf⟩ halg
  obtain ⟨D,⟨a,ha,he,hq⟩,hd,hh⟩ :=
    (hf.and_eventually ((eventually_gt_atTop 1).and
      (h _ irrational_rokickiConstant' halg η hη))).exists
  have hd₀ : 0 < (D : ℝ) := by positivity
  have hr := residual_small (by omega : 0 < D) he
  have hu := hr.trans_lt ((div_lt_one (by positivity : 0 < (D:ℝ)^ε)).mpr (one_lt_rpow
    (by exact_mod_cast hd : (1:ℝ) < D) hε))
  obtain ⟨hl,hu'⟩ := numerator_range ha hu
  apply (hh a hl hu').not_ge
  unfold weightedResidual
  refine (div_le_div_of_nonneg_right (mul_le_mul hr hq (by positivity) (by positivity))
    (by positivity)).trans_eq ?_
  rw [rpow_sub hd₀]
  field_simp

end RokickiConstant.MixedPower

#print axioms RokickiConstant.MixedPower.weightedTest_of_lower
