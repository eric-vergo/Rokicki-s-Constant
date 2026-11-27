/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude (Anthropic)
-/
import Mathlib.NumberTheory.LSeries.PrimesInAP
import RokickiConstant.General.Decoding

/-!
# Bit coordinates of the odd primes

Rokicki's constant records one bit of each odd prime: the bit of weight `2`, which is `1` exactly
when `p ≡ 3 (mod 4)`. Recording the bit of weight `2 ^ j` instead gives a family of constants
$$`\rho_j = \sum_{k \geq 0} \frac{\lfloor p_{k+2} / 2^j \rfloor \bmod 2}{2^{k+1}},`
the **prime-bit coordinates**. Coordinate `0` is the constant `1`: every odd prime has last bit
`1`, so its digit string is all ones. Coordinate `1` is Rokicki's constant.

For `j ≥ 1` the digit string of `ρⱼ` is not eventually `1`: by Dirichlet's theorem there are
infinitely many primes `p ≡ 1 (mod 2 ^ (j + 1))`, and each has bit `j` equal to `0`. So the digits
are the actual binary digits of `ρⱼ`, read off by the floor function
(`nat_floor_two_pow_mul_tsum_mod_two`). Together, the coordinates `ρ₁, …, ρₘ₋₁` recover every odd
prime modulo `2 ^ m`, and hence every odd prime below `2 ^ m`.

## Main definitions

* `RokickiConstant.primeBit j k`: the bit of weight `2 ^ j` of the `k`-th odd prime.
* `Real.primeBitCoordinate j`: the prime-bit coordinate `ρⱼ`.

## Main statements

* `Real.primeBitCoordinate_zero`: `ρ₀ = 1`.
* `Real.primeBitCoordinate_one`: `ρ₁ = ρ`.
* `RokickiConstant.primeBit_frequently_ne_one`: for `j ≥ 1` the digits of `ρⱼ` are not
  eventually `1` (Dirichlet's theorem).
* `Real.nat_floor_two_pow_succ_mul_primeBitCoordinate_mod_two`: for `j ≥ 1` the `k`-th binary
  digit of `ρⱼ` is bit `j` of the `k`-th odd prime.
* `RokickiConstant.oddPrime_mod_two_pow_eq`: the `k`-th odd prime modulo `2 ^ m`, decoded from
  `ρ₁, …, ρₘ₋₁`.
* `RokickiConstant.oddPrime_eq_of_lt_two_pow`: an odd prime below `2 ^ m`, decoded from
  `ρ₁, …, ρₘ₋₁`.

## Tags

Rokicki's constant, binary expansion, bits of primes, Dirichlet's theorem
-/

set_option doc.verso true
set_option doc.verso.suggestions false

open Finset

/-- The low `m` bits of a natural number: `n % 2 ^ m = ∑_{j < m} (⌊n / 2 ^ j⌋ mod 2) · 2 ^ j`. -/
theorem Nat.mod_two_pow_eq_sum (n m : ℕ) :
    n % 2 ^ m = ∑ j ∈ range m, n / 2 ^ j % 2 * 2 ^ j := by
  induction m with
  | zero => simp [Nat.mod_one]
  | succ m ih => rw [Nat.mod_pow_succ, ih, sum_range_succ, mul_comm (2 ^ m)]

namespace RokickiConstant

open Real

/-- The bit of weight `2 ^ j` in the binary representation of the `k`-th odd prime. -/
noncomputable def primeBit (j k : ℕ) : ℕ := oddPrime k / 2 ^ j % 2

/-- Prime bits are binary digits. -/
theorem primeBit_le_one (j k : ℕ) : primeBit j k ≤ 1 :=
  Nat.le_of_lt_succ (Nat.mod_lt _ two_pos)

/-- The last bit of every odd prime is `1`. -/
theorem primeBit_zero (k : ℕ) : primeBit 0 k = 1 := by
  rw [primeBit, pow_zero, Nat.div_one]
  rcases oddPrime_mod_four k with h | h <;> omega

/-- The bit of weight `2` of an odd prime is Rokicki's digit. -/
theorem primeBit_one (k : ℕ) : primeBit 1 k = rokickiDigit k := by
  rw [primeBit, pow_one]
  rcases oddPrime_mod_four k with h | h
  · rw [rokickiDigit_eq_zero_iff.mpr h]
    omega
  · rw [rokickiDigit_eq_one_iff.mpr h]
    omega

/-- A prime that is `1` modulo `2 ^ (j + 1)`, with `j ≥ 1`, has bit `j` equal to `0`. -/
theorem primeBit_eq_zero_of_mod {j k : ℕ} (hj : 1 ≤ j) (h : oddPrime k % 2 ^ (j + 1) = 1) :
    primeBit j k = 0 := by
  rw [primeBit, ← Nat.mod_mul_right_div_self, ← pow_succ, h]
  exact Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega))

/-- Every prime above `3` is an odd prime `oddPrime k`, with `k` determined by its rank. -/
theorem exists_oddPrime_eq {p : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) : ∃ k, oddPrime k = p := by
  have hc := Nat.nth_count hp
  obtain ⟨i, hi⟩ : ∃ i, Nat.count Nat.Prime p = i + 1 := by
    refine Nat.exists_eq_add_one_of_ne_zero fun h0 ↦ ?_
    rw [h0, Nat.nth_prime_zero_eq_two] at hc
    omega
  exact ⟨i, by rw [oddPrime, ← hi, hc]⟩

/-- **The digits of `ρⱼ` are not eventually `1`** for `j ≥ 1`: by Dirichlet's theorem there are
infinitely many primes `p ≡ 1 (mod 2 ^ (j + 1))`, and bit `j` of each of them is `0`. -/
theorem primeBit_frequently_ne_one {j : ℕ} (hj : 1 ≤ j) (N : ℕ) :
    ∃ k, N ≤ k ∧ primeBit j k ≠ 1 := by
  have : NeZero (2 ^ (j + 1)) := ⟨by positivity⟩
  obtain ⟨p, hpN, hp, hp1⟩ :=
    Nat.forall_exists_prime_gt_and_eq_mod (q := 2 ^ (j + 1)) isUnit_one (oddPrime N)
  have h3 : 3 ≤ p := by have := oddPrime_zero ▸ oddPrime_strictMono.monotone (Nat.zero_le N); omega
  obtain ⟨k, rfl⟩ := exists_oddPrime_eq hp h3
  have hmod : oddPrime k % 2 ^ (j + 1) = 1 := by
    rw [(ZMod.natCast_eq_natCast_iff' _ 1 _).mp (by rw [Nat.cast_one]; exact hp1)]
    exact Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))
  refine ⟨k, (oddPrime_strictMono.lt_iff_lt.mp hpN).le, ?_⟩
  rw [primeBit_eq_zero_of_mod hj hmod]
  exact zero_ne_one

end RokickiConstant

namespace Real

open RokickiConstant

/-- The **prime-bit coordinate** `ρⱼ`: the number whose `k`-th binary digit is the bit of weight
`2 ^ j` of the `k`-th odd prime. -/
noncomputable def primeBitCoordinate (j : ℕ) : ℝ := ∑' k : ℕ, (primeBit j k : ℝ) / 2 ^ (k + 1)

/-- Coordinate `0` is `1`, the value of the all-ones digit string. -/
theorem primeBitCoordinate_zero : primeBitCoordinate 0 = 1 := by
  simpa only [primeBitCoordinate, primeBit_zero, Nat.cast_one, pow_succ', div_div] using
    tsum_geometric_two' 1

/-- Coordinate `1` is Rokicki's constant. -/
theorem primeBitCoordinate_one : primeBitCoordinate 1 = rokickiConstant := by
  simp only [primeBitCoordinate, primeBit_one, rokickiConstant]

/-- Every prime-bit coordinate lies in `[0, 1]`. -/
theorem primeBitCoordinate_mem_Icc (j : ℕ) : primeBitCoordinate j ∈ Set.Icc (0 : ℝ) 1 := by
  rw [primeBitCoordinate, ← binaryTail_zero]
  exact binaryTail_mem_Icc (primeBit_le_one j) 0

/-- For `j ≥ 1`, `⌊2 ^ n ρⱼ⌋` is the integer whose binary digits are bit `j` of the first `n` odd
primes. -/
theorem nat_floor_two_pow_mul_primeBitCoordinate {j : ℕ} (hj : 1 ≤ j) (n : ℕ) :
    ⌊2 ^ n * primeBitCoordinate j⌋₊ = ∑ k ∈ range n, primeBit j k * 2 ^ (n - 1 - k) :=
  nat_floor_two_pow_mul_tsum (primeBit_le_one j) (primeBit_frequently_ne_one hj) n

/-- **Digit decoding of `ρⱼ`.** For `j ≥ 1` the `k`-th binary digit of `ρⱼ`, the last bit of
`⌊2 ^ (k + 1) ρⱼ⌋`, is bit `j` of the `k`-th odd prime. -/
theorem nat_floor_two_pow_succ_mul_primeBitCoordinate_mod_two {j : ℕ} (hj : 1 ≤ j) (k : ℕ) :
    ⌊2 ^ (k + 1) * primeBitCoordinate j⌋₊ % 2 = primeBit j k :=
  nat_floor_two_pow_mul_tsum_mod_two (primeBit_le_one j) (primeBit_frequently_ne_one hj) k

/-- For `j ≥ 1` the fractional part of `2 ^ n ρⱼ` is the binary tail of its digits. -/
theorem fract_two_pow_mul_primeBitCoordinate {j : ℕ} (hj : 1 ≤ j) (n : ℕ) :
    Int.fract (2 ^ n * primeBitCoordinate j) = binaryTail (primeBit j) n :=
  fract_two_pow_mul_tsum (primeBit_le_one j) (primeBit_frequently_ne_one hj) n

/-- For `j ≥ 1` the coordinate `ρⱼ` is strictly less than `1`. -/
theorem primeBitCoordinate_lt_one {j : ℕ} (hj : 1 ≤ j) : primeBitCoordinate j < 1 := by
  rw [primeBitCoordinate, ← binaryTail_zero]
  exact binaryTail_lt_one (primeBit_le_one j) (primeBit_frequently_ne_one hj) 0

end Real

namespace RokickiConstant

open Real

/-- The `k`-th odd prime modulo `2 ^ m` from its bits. -/
theorem oddPrime_mod_two_pow_eq_sum_primeBit (k m : ℕ) :
    oddPrime k % 2 ^ m = ∑ j ∈ range m, primeBit j k * 2 ^ j :=
  Nat.mod_two_pow_eq_sum _ m

/-- **Decoding the odd primes modulo `2 ^ m`.** For `m ≥ 1`, the `k`-th odd prime modulo `2 ^ m`
is `1 + ∑_{1 ≤ j < m} bⱼ 2 ^ j`, where `bⱼ` is the last bit of `⌊2 ^ (k + 1) ρⱼ⌋`. -/
theorem oddPrime_mod_two_pow_eq (k : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    oddPrime k % 2 ^ m =
      1 + ∑ j ∈ Ico 1 m, ⌊2 ^ (k + 1) * primeBitCoordinate j⌋₊ % 2 * 2 ^ j := by
  rw [oddPrime_mod_two_pow_eq_sum_primeBit, range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega),
    primeBit_zero, pow_zero, one_mul]
  congr 1
  refine sum_congr rfl fun j hj ↦ ?_
  rw [nat_floor_two_pow_succ_mul_primeBitCoordinate_mod_two (mem_Ico.mp hj).1]

/-- **Decoding an odd prime below `2 ^ m`.** If the `k`-th odd prime is less than `2 ^ m`, it is
`1 + ∑_{1 ≤ j < m} bⱼ 2 ^ j`, where `bⱼ` is the last bit of `⌊2 ^ (k + 1) ρⱼ⌋`. -/
theorem oddPrime_eq_of_lt_two_pow {k m : ℕ} (h : oddPrime k < 2 ^ m) :
    oddPrime k = 1 + ∑ j ∈ Ico 1 m, ⌊2 ^ (k + 1) * primeBitCoordinate j⌋₊ % 2 * 2 ^ j := by
  have hm : 1 ≤ m := by
    by_contra! h0
    rw [Nat.lt_one_iff.mp h0, pow_zero] at h
    exact (oddPrime_pos k).ne' (Nat.lt_one_iff.mp h)
  rw [← oddPrime_mod_two_pow_eq k hm, Nat.mod_eq_of_lt h]

end RokickiConstant
