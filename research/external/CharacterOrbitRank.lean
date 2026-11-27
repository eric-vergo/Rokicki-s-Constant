/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.external.Shiu
import research.CharacterOrbitFive

/-! # Exact-order sums of the values of complex characters at coprime primes -/

namespace RokickiConstant.External

variable {q b : ℕ} [NeZero q]

/-- The divisor-indexed family of exact-order power sums is rationally linearly independent. -/
theorem characterOrbitRank (hb : 2 ≤ b) (χ : DirichletCharacter ℂ q) (hχ : 0 < orderOf χ) :
    CharacterOrbitRank χ b :=
  (shiuHypothesis (Nat.pos_of_neZero q)).characterOrbitRank hb χ hχ

/-- Each nonprincipal exact-order orbit has irrational real part. -/
theorem irrational_re_characterOrbitReading (hb : 2 ≤ b) (χ : DirichletCharacter ℂ q)
    (hχ : 0 < orderOf χ) {e : ℕ} (he : e ∣ orderOf χ) (he' : 1 < e) :
    Irrational (characterOrbitReading χ b e).re :=
  (shiuHypothesis (Nat.pos_of_neZero q)).irrational_re_characterOrbitReading hb χ hχ he he'

/-- For every order-five complex character, twice the real part of its first two power
readings is irrational. -/
theorem irrational_two_mul_re_character_add_square (hb : 2 ≤ b)
    (χ : DirichletCharacter ℂ q) (hχ : orderOf χ = 5) :
    Irrational (2 * ((∑' n : ℕ, χ (coprimePrimeUnit q n) / (b : ℂ) ^ (n + 1)) +
      (∑' n : ℕ, (χ ^ 2) (coprimePrimeUnit q n) / (b : ℂ) ^ (n + 1))).re) :=
  (shiuHypothesis (Nat.pos_of_neZero q)).irrational_two_mul_re_character_add_square hb χ hχ

end RokickiConstant.External

#print axioms RokickiConstant.External.characterOrbitRank
#print axioms RokickiConstant.External.irrational_re_characterOrbitReading
#print axioms RokickiConstant.External.irrational_two_mul_re_character_add_square
