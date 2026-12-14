/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.external.EvenSquareCellTargets
import research.external.EvenSquareFrequency

/-! # Finite residue tests for dyadic intervals -/

open Finset
namespace RokickiConstant.EvenSquares

/-- Membership in an open dyadic interval is exactly equality of a finite integer
prefix, because the probability is irrational. -/
theorem cell_iff {m : ℕ} (hm : 0 < m) (k j : ℕ) :
    cell k j m ↔ ∑ i ∈ range k, bit (2 * m) i * 2 ^ (k - 1 - i) = j := by
  let b := 2 * m
  have hb : 2 ≤ b := by unfold b; omega
  have hi : Irrational ((2 : ℝ) ^ k * classMass b) := by
    simpa using (irrational_natCast_mul_iff (n := 2 ^ k)).mpr
      ⟨by positivity, irrational_mass hb⟩
  let z := ∑ i ∈ range k, bit b i * 2 ^ (k - 1 - i)
  have he : 2 ^ k * classMass b - binaryTail (bit b) k = (z : ℝ) := by
    rw [classMass_eq, binaryTail_zero]
    unfold z
    push_cast
    exact two_pow_mul_tsum_sub_binaryTail (bit_le b) k
  obtain ⟨hl, hu⟩ := binaryTail_mem_Icc (bit_le b) k
  change ((j : ℝ) < 2 ^ k * classMass b ∧ 2 ^ k * classMass b < (j : ℝ) + 1) ↔ z = j
  constructor
  · rintro ⟨h, h'⟩
    have h₁ : j < z + 1 := by exact_mod_cast (by linarith : (j : ℝ) < z + 1)
    have h₂ : z < j + 1 := by exact_mod_cast (by linarith : (z : ℝ) < j + 1)
    omega
  · rintro rfl
    refine ⟨lt_of_le_of_ne (by linarith) (hi.ne_nat z).symm, lt_of_le_of_ne (by linarith) ?_⟩
    simpa using hi.ne_nat (z + 1)

private theorem dvd_shift {q m n : ℕ} (hp : q.Prime) (h : q < oddPrime n) :
    q ∣ 2 * (m + modulus n) ↔ q ∣ 2 * m := by
  have hd : q ∣ modulus n := by
    by_cases hq : q = 2
    · rw [hq]; exact dvd_mul_right _ _
    obtain ⟨i, rfl⟩ := oddPrime_index hp (by have := hp.two_le; omega)
    exact dvd_mul_of_dvd_right (dvd_prod_of_mem oddPrime
      (mem_range.mpr (oddPrime_strictMono.lt_iff_lt.mp h))) _
  rw [mul_add, Nat.dvd_add_left (dvd_mul_of_dvd_right hd 2)]

private theorem fresh_shift (m n q : ℕ) (h : q < oddPrime n) :
    fresh (2 * (m + modulus n)) q ↔ fresh (2 * m) q := by
  have h₄ : 4 ∣ 2 * (m + modulus n) ↔ 4 ∣ 2 * m := by
    have : 2 ∣ modulus n := dvd_mul_right _ _
    omega
  by_cases hp : q.Prime
  · simp only [fresh, hp, dvd_shift hp h, h₄]
    have he : ∀ r < q, r.Prime → (r ∣ 2 * (m + modulus n) ↔ r ∣ 2 * m) :=
      fun r hr hrp ↦ dvd_shift hrp (hr.trans h)
    grind
  · simp [fresh, hp]

private theorem nth_transfer {b c L i : ℕ} (hb : 2 ≤ b)
    (h : ∀ q < L, fresh b q ↔ fresh c q) (hi : Nat.nth (fresh b) i < L) :
    Nat.nth (fresh c) i = Nat.nth (fresh b) i := by
  classical
  let q := Nat.nth (fresh b) i
  have he : Nat.count (fresh c) q = Nat.count (fresh b) q := by
    rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
    congr 1
    exact filter_congr fun r hr ↦ (h r ((mem_range.mp hr).trans hi)).symm
  have hs := Nat.nth_count ((h q hi).mp (Nat.nth_mem_of_infinite (fresh_infinite hb) i))
  rw [he, Nat.count_nth_of_infinite (fresh_infinite hb)] at hs
  exact hs

private theorem decided_transfer {m t : ℕ} (hm : 0 < m) (ht : 0 < t) (k j N : ℕ)
    (h : ∀ q < oddPrime (N + k), fresh (2 * m) q ↔ fresh (2 * t) q)
    (hd : decidedCell k j N m) : decidedCell k j N t := by
  have he (i : ℕ) (hi : i < k) := nth_transfer (by omega : 2 ≤ 2 * m) h (hd.1 i hi)
  refine ⟨fun i hi ↦ (he i hi).trans_lt (hd.1 i hi), (cell_iff ht k j).mpr ?_⟩
  rw [← (cell_iff hm k j).mp hd.2]
  exact sum_congr rfl fun i hi ↦ by rw [bit, bit, he i (mem_range.mp hi)]

/-- The truncated event depends only on the parity and the odd-prime divisors
through the cutoff. -/
theorem decided_period (k j N m : ℕ) (hm : 0 < m) :
    decidedCell k j N (m + modulus (N + k)) ↔ decidedCell k j N m :=
  ⟨decided_transfer (by omega) hm k j N (fresh_shift m _),
   decided_transfer hm (by omega) k j N fun q h ↦ (fresh_shift m _ q h).symm⟩

end RokickiConstant.EvenSquares
