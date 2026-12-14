/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.external.EvenSquareCantor
import research.external.EvenSquareLeast

/-! # Strata of even exponents with a given first missing prime -/

open Finset
namespace RokickiConstant.EvenSquares

theorem prime_coprime_modulus (n : ℕ) : (oddPrime n).Coprime (modulus n) := by
  have h := oddPrime_strictMono.monotone (Nat.zero_le n)
  rw [oddPrime_zero] at h
  apply Nat.Coprime.mul_right
  · exact (Nat.coprime_primes (prime_oddPrime n) Nat.prime_two).mpr (by omega)
  · exact Nat.Coprime.prod_right fun i hi ↦
      (Nat.coprime_primes (prime_oddPrime n) (prime_oddPrime i)).mpr
        (oddPrime_strictMono (mem_range.mp hi)).ne'

/-- At the first failure of divisibility, the least free test is the corresponding prime. -/
theorem first_of_stratum {n m : ℕ} (hm : 0 < m) (h : modulus n ∣ m)
    (h' : ¬ modulus (n + 1) ∣ m) : Nat.nth (fresh (2 * m)) 0 = oddPrime n := by
  classical
  have h₂ : 2 ∣ m := dvd_trans (dvd_mul_right 2 _) h
  have h₄ : 4 ∣ 2 * m := by omega
  have hp := prime_oddPrime n
  have hn : ¬ oddPrime n ∣ 2 * m := by
    intro hd
    have hcop := prime_coprime_modulus n
    rw [modulus_succ] at h'
    exact h' (hcop.symm.mul_dvd_of_dvd_of_dvd h
      ((hcop.of_dvd_right (dvd_mul_right 2 _)).dvd_of_dvd_mul_left hd))
  have hq : fresh (2 * m) (oddPrime n) := by
    have h3 := oddPrime_strictMono.monotone (Nat.zero_le n)
    rw [oddPrime_zero] at h3
    exact ⟨hp, by omega, Or.inl hn⟩
  have hi := fresh_infinite (by omega : 2 ≤ 2 * m)
  have hf := Nat.nth_mem_of_infinite hi 0
  have hl := Nat.nth_monotone hi (Nat.zero_le (Nat.count (fresh (2 * m)) (oddPrime n)))
  rw [Nat.nth_count hq] at hl
  refine hl.antisymm (le_of_not_gt fun hlt ↦ ?_)
  have h3 := hf.1.two_le
  have hne := hf.2.1
  obtain ⟨i, hi'⟩ := oddPrime_index hf.1 (by omega)
  rw [fresh_of_four_dvd h₄] at hf hi'
  have hd := hf.2.2
  rw [← hi'] at hd
  rw [fresh_of_four_dvd h₄, ← hi'] at hlt
  exact hd (dvd_mul_of_dvd_right (dvd_trans
    (dvd_mul_of_dvd_right (dvd_prod_of_mem oddPrime
      (mem_range.mpr (oddPrime_strictMono.lt_iff_lt.mp hlt))) 2) h) _)

theorem stratum_below {n m : ℕ} (hm : 0 < m) (h : modulus n ∣ m)
    (h' : ¬ modulus (n + 1) ∣ m) :
    classMass (2 * m) < 1 / 2 ↔ oddPrime n % 4 = 1 := by
  have H := (leastLaw_proof (by omega : 2 ≤ 2 * m) (even_two_mul m)).2.2.2.2
  rw [first_of_stratum hm h h'] at H
  exact H

/-- Number of radices whose downward bias is decided by the first n tests. -/
noncomputable def cutoffCount (n X : ℕ) : ℕ := by
  classical
  exact #{i ∈ range X | classMass (2 * (i + 1)) < 1 / 2 ∧ ¬ modulus n ∣ i + 1}

theorem cutoff_zero (X : ℕ) : cutoffCount 0 X = 0 := by
  classical
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro i hi
  obtain ⟨_, hb, hd⟩ := mem_filter.mp hi
  have h := ((biasLaw_proof (by omega : 2 ≤ 2 * (i + 1))).2.2.1.mp hb).1
  exact hd (by simp [modulus]; omega)

theorem cutoff_succ (n X : ℕ) :
    (cutoffCount (n + 1) X : ℝ) = cutoffCount n X +
      if oddPrime n % 4 = 1 then ((X / modulus n : ℕ) : ℝ) - (X / modulus (n + 1) : ℕ)
      else 0 := by
  classical
  rw [← Nat.card_multiples, ← Nat.card_multiples]
  unfold cutoffCount
  split
  · simp only [← sum_boole, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    have h : modulus (n + 1) ∣ i + 1 → modulus n ∣ i + 1 := by
      rw [modulus_succ]
      exact dvd_trans (dvd_mul_right _ _)
    have he := @stratum_below n (i + 1) (Nat.succ_pos i)
    split_ifs <;> norm_num <;> grind
  · rw [add_zero]
    congr 2
    ext i
    simp only [mem_filter]
    have h : modulus (n + 1) ∣ i + 1 → modulus n ∣ i + 1 := by
      rw [modulus_succ]
      exact dvd_trans (dvd_mul_right _ _)
    have he := @stratum_below n (i + 1) (Nat.succ_pos i)
    grind

theorem cutoff_bounds (n X : ℕ) :
    cutoffCount n X ≤ belowCount X ∧ belowCount X ≤ cutoffCount n X + X / modulus n := by
  classical
  unfold cutoffCount belowCount
  refine ⟨card_le_card fun i hi ↦ ?_, ?_⟩
  · exact mem_filter.mpr ⟨(mem_filter.mp hi).1, (mem_filter.mp hi).2.1⟩
  rw [← Nat.card_multiples]
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro i hi
  simp only [mem_union, mem_filter] at *
  tauto

end RokickiConstant.EvenSquares
