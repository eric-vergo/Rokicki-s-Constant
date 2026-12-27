/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, GPT-6.3 Astra (OpenAI)
-/
import RokickiConstant.Irrational
import RokickiConstantPNT.CharacterSums

/-! # Irrationality via the prime number theorem in arithmetic progressions -/

namespace RokickiConstant.PNT

/-- Rokicki's constant is irrational, with linear growth of the character sums excluded by the
prime number theorem in arithmetic progressions. -/
theorem irrational_rokickiConstant : Irrational Real.rokickiConstant :=
  irrational_rokickiConstant_of_not_linear not_exists_abs_sum_chi4_sub_mul_le

end RokickiConstant.PNT
