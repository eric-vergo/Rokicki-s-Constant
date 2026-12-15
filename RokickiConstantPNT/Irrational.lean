/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, GPT-6.3 Astra (OpenAI)
-/
import RokickiConstant.CharacterSums
import RokickiConstantPNT.CharacterSums

/-! # Irrationality via the prime number theorem in arithmetic progressions -/

namespace RokickiConstant.PNT

/-- The library constant is irrational by the progression estimate and the Euler product. -/
theorem irrational_rokickiConstant : Irrational Real.rokickiConstant := by
  refine irrational_tsum_div_two_pow Real.rokickiDigit_le_one fun p hp hd ↦ ?_
  have ha : Function.EventuallyPeriodic (fun k ↦ ZMod.χ₄ (oddPrime k)) p :=
    hd.mono fun n hn ↦ by simp only [χ₄_oddPrime, hn]
  obtain ⟨c, C, hC⟩ := ha.exists_abs_sum_sub_mul_le hp
  by_cases hc : (c : ℝ) = 0
  · exact RokickiConstant.not_exists_abs_sum_chi4_le ⟨C, fun n ↦ by simpa [hc] using hC n⟩
  · exact not_exists_abs_sum_chi4_sub_mul_le ⟨c, hc, C, hC⟩

end RokickiConstant.PNT
