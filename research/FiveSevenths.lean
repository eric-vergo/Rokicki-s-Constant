/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.ResidualOrderTargets

/-! # A quadratic approximation with no two-part saving -/

open Real Finset
namespace RokickiConstant.MixedPower

private theorem first_eight :
    rokickiConstant ∈ Set.Icc (179/256 : ℝ) (180/256) := by
  have h₅ : Nat.nth Nat.Prime 5 = 13 := Nat.nth_count (by decide : Nat.Prime 13)
  have h₆ : Nat.nth Nat.Prime 6 = 17 := Nat.nth_count (by decide : Nat.Prime 17)
  have h₇ : Nat.nth Nat.Prime 7 = 19 := Nat.nth_count (by decide : Nat.Prime 19)
  have h₈ : Nat.nth Nat.Prime 8 = 23 := Nat.nth_count (by decide : Nat.Prime 23)
  have h := two_pow_mul_tsum_sub_binaryTail rokickiDigit_le_one 8
  change 2 ^ 8 * rokickiConstant - binaryTail rokickiDigit 8 = _ at h
  norm_num [sum_range_succ, rokickiDigit, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven, Nat.nth_prime_four_eq_eleven,
    h₅,h₆,h₇,h₈] at h
  obtain ⟨hl,hu⟩ := binaryTail_mem_Icc rokickiDigit_le_one 8
  constructor <;> linarith

theorem fiveSeventhsLaw_proof : fiveSeventhsLaw := by
  have h₅ : (5:ℕ).factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
  have h₇ : (ordCompl[2] 7 : ℕ) = 7 :=
    (Nat.ordCompl_eq_self_iff_zero_or_not_dvd 7 Nat.prime_two).mpr (.inr (by decide))
  obtain ⟨hl,hu⟩ := first_eight
  have hw : weightedResidual rokickiConstant 7 5 = (5 - 7*rokickiConstant) * 7 := by
    norm_num [weightedResidual, h₅,h₇]
    rw [abs_of_neg (by linarith)]
    ring
  refine ⟨first_eight, abs_lt.mpr ⟨by linarith, by linarith⟩, ?_, ?_, ?_⟩
  · rw [hw]; linarith
  · rw [hw]; linarith
  · intro η hη
    rw [h₅,h₇,pow_zero,one_mul]
    simpa using rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 7)
      (show 1-η < 1 by linarith)

end RokickiConstant.MixedPower

#print axioms RokickiConstant.MixedPower.fiveSeventhsLaw_proof
