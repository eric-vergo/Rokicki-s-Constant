/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CharacterOrbitRank

/-! # The order-five orbit as the real part of two prime character series -/

namespace RokickiConstant

open ComplexConjugate Finset

/-- For a complex character of order five, twice the real part of the sum of its first and
second prime readings is irrational. -/
theorem ShiuHypothesis.irrational_two_mul_re_character_add_square {q b : ℕ} [NeZero q]
    (H : ShiuHypothesis q) (hb : 2 ≤ b) (χ : DirichletCharacter ℂ q) (hχ : orderOf χ = 5) :
    Irrational (2 * ((∑' n : ℕ, χ (coprimePrimeUnit q n) / (b : ℂ) ^ (n + 1)) +
      (∑' n : ℕ, (χ ^ 2) (coprimePrimeUnit q n) / (b : ℂ) ^ (n + 1))).re) := by
  let Z (j : ℕ) := ∑' n : ℕ, (χ ^ j) (coprimePrimeUnit q n) / (b : ℂ) ^ (n + 1)
  have hz (u : (ZMod q)ˣ) : χ u ^ 5 = 1 := by
    rw [← MulChar.pow_apply_coe, ← hχ, pow_orderOf_eq_one, MulChar.one_apply_coe]
  have hconj (j k : ℕ) (hjk : j + k = 5) : Z k = conj (Z j) := by
    simp only [Z, Complex.conj_tsum]
    apply tsum_congr
    intro n
    simp only [map_div₀, map_pow, map_natCast, MulChar.pow_apply_coe]
    congr 1
    let z := χ (coprimePrimeUnit q n)
    have hz' : z ^ 5 = 1 := hz _
    have hn : z ≠ 0 := fun h ↦ by simp [h] at hz'
    change z ^ k = conj z ^ j
    rw [← Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one hz' (by decide)), inv_pow]
    apply (mul_left_inj' (pow_ne_zero j hn)).mp
    rw [← pow_add, Nat.add_comm, hjk, hz', inv_mul_cancel₀ (pow_ne_zero j hn)]
  have hzero : orderOf (χ ^ 0) = 1 := by simp
  have hpow (j : ℕ) (hj : 0 < j) (hj' : j < 5) : orderOf (χ ^ j) = 5 := by
    rw [orderOf_pow' _ hj.ne', hχ, (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr
      (Nat.not_dvd_of_pos_of_lt hj hj') |>.gcd_eq_one, Nat.div_one]
  have horb : characterOrbitReading χ b 5 = Z 1 + Z 2 + Z 3 + Z 4 := by
    simp only [characterOrbitReading, hχ, sum_filter, sum_range_succ, sum_range_zero, hzero,
      show (1 : ℕ) ≠ 5 by decide, ite_false, hpow 1 (by decide) (by decide),
      hpow 2 (by decide) (by decide), hpow 3 (by decide) (by decide),
      hpow 4 (by decide) (by decide), ite_true, zero_add, Z]
  have hirr := H.irrational_re_characterOrbitReading hb χ (by omega)
    (show 5 ∣ orderOf χ by rw [hχ]) (by decide)
  rw [horb, hconj 2 3 rfl, hconj 1 4 rfl] at hirr
  convert hirr using 1
  simp only [Complex.add_re, Complex.conj_re]
  simp [Z, two_mul, add_comm, add_left_comm]

end RokickiConstant
