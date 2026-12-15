/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.SmoothExampleTargets

/-! # The three-digit control for a joint two-prime hit -/

open Real Finset
namespace RokickiConstant.MixedPower

private theorem three_digits : (5:ℝ)/8 ≤ rokickiConstant ∧ rokickiConstant ≤ 6/8 := by
  have h := two_pow_mul_tsum_sub_binaryTail rokickiDigit_le_one 3
  change 2 ^ 3 * rokickiConstant - binaryTail rokickiDigit 3 = _ at h
  norm_num [sum_range_succ, rokickiDigit, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven] at h
  obtain ⟨hl,hu⟩ := binaryTail_mem_Icc rokickiDigit_le_one 3
  constructor <;> linarith

theorem smoothExampleLaw_proof : smoothExampleLaw := by
  have h₈ : (8:ℕ).factorization = Finsupp.single 2 3 := Nat.prime_two.factorization_pow (k := 3)
  have h₉ : (9:ℕ).factorization = Finsupp.single 3 2 := Nat.prime_three.factorization_pow (k := 2)
  obtain ⟨hl,hu⟩ := three_digits
  have hab : (9:ℝ)*rokickiConstant - 8 < 0 := by linarith
  refine ⟨by unfold primitivePair; decide, ?_⟩
  rw [← sqrt_eq_rpow, show √(9:ℝ) = 3 by
    rw [sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
    norm_num]
  norm_num [smoothResidual, smoothPart, h₈, h₉, Finsupp.single_apply, abs_of_neg hab]
  constructor
  · linarith
  constructor <;> linarith

end RokickiConstant.MixedPower

#print axioms RokickiConstant.MixedPower.smoothExampleLaw_proof
