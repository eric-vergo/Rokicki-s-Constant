/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude (Anthropic)
-/
import RokickiConstant.Defs
import RokickiConstant.General.Irrational

/-!
# Decoding the primes modulo `4` from Rokicki's constant

Rokicki's constant `ρ = ∑ₖ bₖ / 2 ^ (k + 1)` stores the digit `bₖ = [pₖ₊₂ ≡ 3 (mod 4)]` of the
`k`-th odd prime. This file shows that the digits can be read back from `ρ` by the floor
function, and records what this decodes.

The general mechanism works for any binary digit sequence `d` that is not eventually `1`.
Writing `x = ∑ₖ d k / 2 ^ (k + 1)`, the identity `2 ^ n x = Aₙ + Tₙ` splits `2 ^ n x` into the
integer `Aₙ` with binary digits `d 0, …, d (n - 1)` and the tail `Tₙ = binaryTail d n ∈ [0, 1]`.
If `d` is not eventually `1` then `Tₙ < 1`, so `⌊2 ^ n x⌋ = Aₙ`, the fractional part of `2 ^ n x`
is `Tₙ`, and the last bit of `⌊2 ^ (n + 1) x⌋` is `d n`. If `d` is also not eventually `0` then
`Tₙ > 0`. Rokicki's digits are neither (they are not eventually periodic, by the irrationality
argument), so both strict bounds hold for `ρ`.

## Main statements

* `nat_floor_two_pow_mul_tsum`, `nat_floor_two_pow_mul_tsum_mod_two`,
  `fract_two_pow_mul_tsum`: the general decoding of a digit sequence that is not eventually `1`.
* `Real.nat_floor_two_pow_mul_rokickiConstant`: `⌊2 ^ n ρ⌋ = A362583 (n + 1)`.
* `Real.nat_floor_two_pow_succ_mul_rokickiConstant_mod_two`: the last bit of `⌊2 ^ (n + 1) ρ⌋`
  is the digit of the `n`-th odd prime.
* `RokickiConstant.oddPrime_mod_four_eq`: the residue of the `n`-th odd prime modulo `4`
  decoded from `ρ`.
* `RokickiConstant.primeRaceLead_eq_sum`: the exact lead of the class `3` over the class `1`
  among the first `n` odd primes, decoded from `ρ`.
* `RokickiConstant.oddPrime_succ_sub_mod_four`: the gap between consecutive odd primes modulo
  `4`, decoded from `ρ`.
* `Real.two_pow_mul_rokickiConstant_sub_oeisA362583`, `Real.fract_two_pow_mul_rokickiConstant`:
  the normalized truncation error after `N` digits is the binary tail and the fractional part of
  `2 ^ N ρ`.
* `Real.rokickiConstant_sub_oeisA362583_div_mem_Ioo`: the truncation error lies strictly between
  `0` and `2 ^ (-N)`.
* `Int.floor_pow_mul_eq_of_mem_Icc`, `round_pow_mul_eq_of_mem_Icc`: truncation and rounding to
  `m` base-`b` digits are constant on an interval whose endpoints agree.
* `Real.floor_ten_pow_mul_rokickiConstant_eq`, `Real.round_ten_pow_mul_rokickiConstant_eq`:
  decimal truncations and roundings of `ρ` certified from finitely many primes.

## Tags

Rokicki's constant, binary expansion, floor, primes modulo 4, prime race, truncation
-/

set_option doc.verso true
set_option doc.verso.suggestions false

open Finset Function

section General

variable {d : ℕ → ℕ}

/-- If the digits are not eventually `1`, no tail equals `1`. -/
theorem binaryTail_lt_one (hd : ∀ k, d k ≤ 1) (h₁ : ∀ N, ∃ k, N ≤ k ∧ d k ≠ 1) (n : ℕ) :
    binaryTail d n < 1 := by
  refine (binaryTail_mem_Icc hd n).2.lt_of_ne fun h ↦ ?_
  obtain ⟨k, hk, hk1⟩ := h₁ n
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hk
  exact hk1 ((binaryTail_eq_one_iff hd).mp h i)

/-- If the digits are not eventually `0`, no tail equals `0`. -/
theorem binaryTail_pos (hd : ∀ k, d k ≤ 1) (h₀ : ∀ N, ∃ k, N ≤ k ∧ d k ≠ 0) (n : ℕ) :
    0 < binaryTail d n := by
  refine (binaryTail_mem_Icc hd n).1.lt_of_ne' fun h ↦ ?_
  obtain ⟨k, hk, hk0⟩ := h₀ n
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hk
  exact hk0 ((binaryTail_eq_zero_iff hd).mp h i)

/-- The integer with binary digits `d 0, …, d (n - 1)`, cast to `ℝ`. -/
private theorem cast_sum_mul_two_pow (n : ℕ) :
    ((∑ k ∈ range n, d k * 2 ^ (n - 1 - k) : ℕ) : ℝ) =
      ∑ k ∈ range n, (d k : ℝ) * 2 ^ (n - 1 - k) := by
  push_cast
  rfl

/-- `2 ^ n x` is the integer with binary digits `d 0, …, d (n - 1)` plus the tail at `n`. -/
theorem two_pow_mul_tsum_eq (hd : ∀ k, d k ≤ 1) (n : ℕ) :
    2 ^ n * (∑' k : ℕ, (d k : ℝ) / 2 ^ (k + 1)) =
      ((∑ k ∈ range n, d k * 2 ^ (n - 1 - k) : ℕ) : ℝ) + binaryTail d n := by
  rw [cast_sum_mul_two_pow, ← two_pow_mul_tsum_sub_binaryTail hd n]
  ring

/-- **Floor decoding.** For digits that are not eventually `1`, `⌊2 ^ n x⌋` is the integer with
binary digits `d 0, …, d (n - 1)`. -/
theorem nat_floor_two_pow_mul_tsum (hd : ∀ k, d k ≤ 1) (h₁ : ∀ N, ∃ k, N ≤ k ∧ d k ≠ 1)
    (n : ℕ) :
    ⌊2 ^ n * ∑' k : ℕ, (d k : ℝ) / 2 ^ (k + 1)⌋₊ = ∑ k ∈ range n, d k * 2 ^ (n - 1 - k) := by
  rw [two_pow_mul_tsum_eq hd n]
  have hT := binaryTail_mem_Icc hd n
  have hA : (0 : ℝ) ≤ ((∑ k ∈ range n, d k * 2 ^ (n - 1 - k) : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [Nat.floor_eq_iff (by linarith [hT.1])]
  exact ⟨by linarith [hT.1], by linarith [binaryTail_lt_one hd h₁ n]⟩

/-- The binary integer of the first `n + 1` digits is twice that of the first `n`, plus `d n`. -/
theorem sum_range_succ_mul_two_pow (n : ℕ) :
    ∑ k ∈ range (n + 1), d k * 2 ^ (n + 1 - 1 - k) =
      2 * ∑ k ∈ range n, d k * 2 ^ (n - 1 - k) + d n := by
  rw [sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one, mul_sum]
  congr 1
  refine sum_congr rfl fun k hk ↦ ?_
  rw [mem_range] at hk
  rw [show n - k = n - 1 - k + 1 by omega, pow_succ]
  ring

/-- **Digit decoding.** For digits that are not eventually `1`, the last bit of
`⌊2 ^ (n + 1) x⌋` is `d n`. -/
theorem nat_floor_two_pow_mul_tsum_mod_two (hd : ∀ k, d k ≤ 1)
    (h₁ : ∀ N, ∃ k, N ≤ k ∧ d k ≠ 1) (n : ℕ) :
    ⌊2 ^ (n + 1) * ∑' k : ℕ, (d k : ℝ) / 2 ^ (k + 1)⌋₊ % 2 = d n := by
  rw [nat_floor_two_pow_mul_tsum hd h₁, sum_range_succ_mul_two_pow, Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt (Nat.lt_succ_of_le (hd n))

/-- For digits that are not eventually `1`, the fractional part of `2 ^ n x` is the tail. -/
theorem fract_two_pow_mul_tsum (hd : ∀ k, d k ≤ 1) (h₁ : ∀ N, ∃ k, N ≤ k ∧ d k ≠ 1) (n : ℕ) :
    Int.fract (2 ^ n * ∑' k : ℕ, (d k : ℝ) / 2 ^ (k + 1)) = binaryTail d n := by
  rw [Int.fract_eq_iff]
  refine ⟨(binaryTail_mem_Icc hd n).1, binaryTail_lt_one hd h₁ n,
    (∑ k ∈ range n, d k * 2 ^ (n - 1 - k) : ℕ), ?_⟩
  rw [two_pow_mul_tsum_eq hd n, Int.cast_natCast]
  ring

end General

section Truncation

/-- **Truncation on an interval.** If `⌊bᵐ lo⌋ = ⌊bᵐ hi⌋`, every `x ∈ [lo, hi]` has the same
truncation to `m` base-`b` digits. -/
theorem Int.floor_pow_mul_eq_of_mem_Icc {lo hi x : ℝ} (b m : ℕ) (hx : x ∈ Set.Icc lo hi)
    (h : ⌊(b : ℝ) ^ m * lo⌋ = ⌊(b : ℝ) ^ m * hi⌋) : ⌊(b : ℝ) ^ m * x⌋ = ⌊(b : ℝ) ^ m * lo⌋ :=
  le_antisymm (h ▸ Int.floor_mono (by gcongr; exact hx.2))
    (Int.floor_mono (by gcongr; exact hx.1))

/-- **Rounding on an interval.** If `bᵐ lo` and `bᵐ hi` round to the same integer, so does
`bᵐ x` for every `x ∈ [lo, hi]`. -/
theorem round_pow_mul_eq_of_mem_Icc {lo hi x : ℝ} (b m : ℕ) (hx : x ∈ Set.Icc lo hi)
    (h : round ((b : ℝ) ^ m * lo) = round ((b : ℝ) ^ m * hi)) :
    round ((b : ℝ) ^ m * x) = round ((b : ℝ) ^ m * lo) := by
  simp only [round_eq] at h ⊢
  exact le_antisymm (h ▸ Int.floor_mono (by gcongr; exact hx.2))
    (Int.floor_mono (by gcongr; exact hx.1))

end Truncation

namespace Real

/-- Rokicki's digits are not eventually `1`. -/
theorem rokickiDigit_frequently_ne_one (N : ℕ) : ∃ k, N ≤ k ∧ rokickiDigit k ≠ 1 := by
  by_contra! h
  refine not_eventuallyPeriodic_rokickiDigit one_pos (Filter.eventually_atTop.mpr ⟨N, ?_⟩)
  intro n hn
  rw [h n hn, h (n + 1) (by omega)]

/-- Rokicki's digits are not eventually `0`. -/
theorem rokickiDigit_frequently_ne_zero (N : ℕ) : ∃ k, N ≤ k ∧ rokickiDigit k ≠ 0 := by
  by_contra! h
  refine not_eventuallyPeriodic_rokickiDigit one_pos (Filter.eventually_atTop.mpr ⟨N, ?_⟩)
  intro n hn
  rw [h n hn, h (n + 1) (by omega)]

/-- **Floor decoding of `ρ`.** `⌊2 ^ n ρ⌋` is the integer with binary digits
`rokickiDigit 0, …, rokickiDigit (n - 1)`, that is, the term `A362583 (n + 1)`. -/
theorem nat_floor_two_pow_mul_rokickiConstant (n : ℕ) :
    ⌊2 ^ n * rokickiConstant⌋₊ = oeisA362583 n :=
  nat_floor_two_pow_mul_tsum rokickiDigit_le_one rokickiDigit_frequently_ne_one n

/-- **Digit decoding of `ρ`.** The last bit of `⌊2 ^ (n + 1) ρ⌋` is the digit of the `n`-th odd
prime. -/
theorem nat_floor_two_pow_succ_mul_rokickiConstant_mod_two (n : ℕ) :
    ⌊2 ^ (n + 1) * rokickiConstant⌋₊ % 2 = rokickiDigit n :=
  nat_floor_two_pow_mul_tsum_mod_two rokickiDigit_le_one rokickiDigit_frequently_ne_one n

/-- The normalized truncation error after `N` digits is the binary tail of Rokicki's digits. -/
theorem two_pow_mul_rokickiConstant_sub_oeisA362583 (N : ℕ) :
    2 ^ N * (rokickiConstant - oeisA362583 N / 2 ^ N) = binaryTail rokickiDigit N := by
  have h := two_pow_mul_tsum_eq rokickiDigit_le_one N
  rw [← rokickiConstant, ← oeisA362583] at h
  rw [mul_sub, mul_div_cancel₀ _ (by positivity), h]
  ring

/-- The normalized truncation error after `N` digits is the fractional part of `2 ^ N ρ`. -/
theorem fract_two_pow_mul_rokickiConstant (N : ℕ) :
    Int.fract (2 ^ N * rokickiConstant) = binaryTail rokickiDigit N :=
  fract_two_pow_mul_tsum rokickiDigit_le_one rokickiDigit_frequently_ne_one N

/-- The normalized truncation errors lie strictly between `0` and `1`. -/
theorem binaryTail_rokickiDigit_mem_Ioo (N : ℕ) :
    binaryTail rokickiDigit N ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨binaryTail_pos rokickiDigit_le_one rokickiDigit_frequently_ne_zero N,
    binaryTail_lt_one rokickiDigit_le_one rokickiDigit_frequently_ne_one N⟩

/-- **Strict truncation bounds.** After the first `N` odd primes, the truncation error of `ρ`
lies strictly between `0` and `2 ^ (-N)`. -/
theorem rokickiConstant_sub_oeisA362583_div_mem_Ioo (N : ℕ) :
    rokickiConstant - oeisA362583 N / 2 ^ N ∈ Set.Ioo (0 : ℝ) (1 / 2 ^ N) := by
  have h := two_pow_mul_rokickiConstant_sub_oeisA362583 N
  have hT := binaryTail_rokickiDigit_mem_Ioo N
  have h2 : (0 : ℝ) < 2 ^ N := by positivity
  rw [← h] at hT
  constructor
  · exact pos_of_mul_pos_right hT.1 h2.le
  · rw [lt_div_iff₀ h2, mul_comm]
    exact hT.2

/-- The dyadic enclosure `A362583 (N + 1) / 2 ^ N < ρ < (A362583 (N + 1) + 1) / 2 ^ N`. -/
theorem rokickiConstant_mem_Ioo (N : ℕ) :
    rokickiConstant ∈ Set.Ioo ((oeisA362583 N : ℝ) / 2 ^ N) ((oeisA362583 N + 1) / 2 ^ N) := by
  have h := rokickiConstant_sub_oeisA362583_div_mem_Ioo N
  rw [add_div]
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- **Certified decimal truncation.** If the two ends of the dyadic enclosure after `N` odd
primes have the same truncation to `m` decimals, that is the truncation of `ρ`. -/
theorem floor_ten_pow_mul_rokickiConstant_eq (N m : ℕ)
    (h : ⌊(10 : ℝ) ^ m * (oeisA362583 N / 2 ^ N)⌋ =
      ⌊(10 : ℝ) ^ m * ((oeisA362583 N + 1) / 2 ^ N)⌋) :
    ⌊(10 : ℝ) ^ m * rokickiConstant⌋ = ⌊(10 : ℝ) ^ m * (oeisA362583 N / 2 ^ N)⌋ := by
  have := Int.floor_pow_mul_eq_of_mem_Icc 10 m (Set.Ioo_subset_Icc_self (rokickiConstant_mem_Ioo N))
  exact_mod_cast this (by exact_mod_cast h)

/-- **Certified decimal rounding.** If the two ends of the dyadic enclosure after `N` odd primes
round to the same integer at `m` decimals, so does `ρ`. -/
theorem round_ten_pow_mul_rokickiConstant_eq (N m : ℕ)
    (h : round ((10 : ℝ) ^ m * (oeisA362583 N / 2 ^ N)) =
      round ((10 : ℝ) ^ m * ((oeisA362583 N + 1) / 2 ^ N))) :
    round ((10 : ℝ) ^ m * rokickiConstant) = round ((10 : ℝ) ^ m * (oeisA362583 N / 2 ^ N)) := by
  have := round_pow_mul_eq_of_mem_Icc 10 m (Set.Ioo_subset_Icc_self (rokickiConstant_mem_Ioo N))
  exact_mod_cast this (by exact_mod_cast h)

end Real

namespace RokickiConstant

open Real

/-- **Decoding the residue modulo `4`.** The `n`-th odd prime is `1 + 2 b` modulo `4`, where `b`
is the last bit of `⌊2 ^ (n + 1) ρ⌋`. -/
theorem oddPrime_mod_four_eq (n : ℕ) :
    oddPrime n % 4 = 1 + 2 * (⌊2 ^ (n + 1) * rokickiConstant⌋₊ % 2) := by
  rw [nat_floor_two_pow_succ_mul_rokickiConstant_mod_two]
  rcases oddPrime_mod_four n with h | h
  · rw [rokickiDigit_eq_zero_iff.mpr h, h]
  · rw [rokickiDigit_eq_one_iff.mpr h, h]

/-- The **prime-race lead** after `n` odd primes: the number of the odd primes
`p₂, …, pₙ₊₁` that are `3` modulo `4`, minus the number that are `1` modulo `4`. -/
noncomputable def primeRaceLead (n : ℕ) : ℤ :=
  #{k ∈ range n | oddPrime k % 4 = 3} - #{k ∈ range n | oddPrime k % 4 = 1}

/-- The prime-race lead is `∑ₖ (2 bₖ - 1)` over Rokicki's digits. -/
theorem primeRaceLead_eq_sum_rokickiDigit (n : ℕ) :
    primeRaceLead n = ∑ k ∈ range n, (2 * (rokickiDigit k : ℤ) - 1) := by
  rw [primeRaceLead, card_filter, card_filter, Nat.cast_sum, Nat.cast_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ ↦ ?_
  rcases oddPrime_mod_four k with h | h
  · rw [rokickiDigit_eq_zero_iff.mpr h, h]
    norm_num
  · rw [rokickiDigit_eq_one_iff.mpr h, h]
    norm_num

/-- The prime-race lead is minus the sum of `χ₄` over the first `n` odd primes. -/
theorem primeRaceLead_eq_neg_sum_χ₄ (n : ℕ) :
    primeRaceLead n = -∑ k ∈ range n, (ZMod.χ₄ (oddPrime k) : ℤ) := by
  rw [primeRaceLead_eq_sum_rokickiDigit, ← sum_neg_distrib]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [χ₄_oddPrime]
  ring

/-- **Decoding the prime-race lead.** The exact lead of the class `3` over the class `1` among
the first `n` odd primes, read from the last bits of `⌊2 ^ (k + 1) ρ⌋` for `k < n`. -/
theorem primeRaceLead_eq_sum (n : ℕ) :
    primeRaceLead n =
      ∑ k ∈ range n, (2 * ((⌊2 ^ (k + 1) * rokickiConstant⌋₊ % 2 : ℕ) : ℤ) - 1) := by
  simp only [nat_floor_two_pow_succ_mul_rokickiConstant_mod_two]
  exact primeRaceLead_eq_sum_rokickiDigit n

/-- The gap between consecutive odd primes is `0` modulo `4` when their digits agree and `2`
modulo `4` otherwise. -/
theorem oddPrime_succ_sub_mod_four_eq_ite_rokickiDigit (n : ℕ) :
    (oddPrime (n + 1) - oddPrime n) % 4 =
      if rokickiDigit n = rokickiDigit (n + 1) then 0 else 2 := by
  have hlt := oddPrime_strictMono (Nat.lt_add_one n)
  rcases oddPrime_mod_four n with h | h <;> rcases oddPrime_mod_four (n + 1) with h' | h'
  · rw [rokickiDigit_eq_zero_iff.mpr h, rokickiDigit_eq_zero_iff.mpr h']
    split_ifs <;> omega
  · rw [rokickiDigit_eq_zero_iff.mpr h, rokickiDigit_eq_one_iff.mpr h']
    norm_num
    omega
  · rw [rokickiDigit_eq_one_iff.mpr h, rokickiDigit_eq_zero_iff.mpr h']
    norm_num
    omega
  · rw [rokickiDigit_eq_one_iff.mpr h, rokickiDigit_eq_one_iff.mpr h']
    split_ifs <;> omega

/-- **Decoding the gaps modulo `4`.** The gap between the `n`-th and `(n + 1)`-th odd primes is
`0` modulo `4` when the last bits of `⌊2 ^ (n + 1) ρ⌋` and `⌊2 ^ (n + 2) ρ⌋` agree, and `2`
modulo `4` otherwise. -/
theorem oddPrime_succ_sub_mod_four (n : ℕ) :
    (oddPrime (n + 1) - oddPrime n) % 4 =
      if ⌊2 ^ (n + 1) * rokickiConstant⌋₊ % 2 = ⌊2 ^ (n + 2) * rokickiConstant⌋₊ % 2 then 0
      else 2 := by
  rw [nat_floor_two_pow_succ_mul_rokickiConstant_mod_two,
    nat_floor_two_pow_succ_mul_rokickiConstant_mod_two]
  exact oddPrime_succ_sub_mod_four_eq_ite_rokickiDigit n

end RokickiConstant
