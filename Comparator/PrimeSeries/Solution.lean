/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, GPT-6.3 Astra (OpenAI)
-/

import RokickiConstantPNT.Irrational

/-! # Irrationality of the binary series over odd primes -/

/-- The binary series recording odd primes congruent to three modulo four is irrational. -/
theorem RokickiConstant.PNT.irrational_prime_series :
    Irrational (∑' k : ℕ,
      (if Nat.nth Nat.Prime (k + 1) % 4 = 3 then (1 : ℝ) else 0) / 2 ^ (k + 1)) := by
  rw [Real.primeSeries_eq_rokickiConstant]
  exact RokickiConstant.PNT.irrational_rokickiConstant
