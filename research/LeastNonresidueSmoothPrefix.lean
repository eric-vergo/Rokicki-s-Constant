/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.QuadraticCharacterPrefix
import RokickiConstant.General.LeastNonresidue
import Mathlib.NumberTheory.SmoothNumbers

/-! # A first nonresidue test from the character prefix and the reciprocal prime sum -/

namespace RokickiConstant.QuadraticCharacterShift
open Finset

variable {p : ℕ} [Fact p.Prime]

private theorem smooth_isSquare {n k : ℕ} (hn : n ∈ Nat.smoothNumbers k)
    (hk : k ≤ leastNonresidue p) : IsSquare (n : ZMod p) := by
  obtain ⟨s,hs,m,hm⟩ := Nat.eq_prod_primes_mul_sq_of_mem_smoothNumbers hn
  rw [hm, Nat.cast_mul,Nat.cast_pow,Nat.cast_prod]
  exact (IsSquare.sq _).mul (isSquare_prod _ fun q hq ↦ by
    have h := Nat.mem_primesBelow.mp (mem_powerset.mp hs hq)
    exact isSquare_of_lt_leastNonresidue h.2.pos (lt_of_lt_of_le h.1 hk))

/-- If all primes below k are squares, the deficit of the character sum up through N
is at most twice the number of integers with a prime factor between k and N. -/
theorem prefix_lower {N k : ℕ} (hN : N < p) (hk : k ≤ leastNonresidue p) :
    (N : ℤ) - 2 * (∑ q ∈ (N+1).primesBelow \ k.primesBelow, (N / q : ℕ) : ℕ) ≤
      prefixSum p (N+1) := by
  let R := Nat.roughNumbersUpTo N k
  have hp (j : ℕ) (hj : j ∈ range (N+1)) :
      (if j = 0 then (0:ℤ) else 1) - 2*(if j ∈ R then 1 else 0) ≤
        quadraticChar (ZMod p) (j : ZMod p) := by
    by_cases hz : j = 0
    · simp [hz,R,Nat.roughNumbersUpTo]
    have hlt : j < p := lt_of_le_of_lt (Nat.le_of_lt_succ (mem_range.mp hj)) hN
    have hn : (j : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact fun h ↦ (not_le.mpr hlt) (Nat.le_of_dvd (Nat.pos_of_ne_zero hz) h)
    by_cases hR : j ∈ R
    · simp only [ite_eq_right hz, ite_eq_left hR]
      rcases quadraticChar_dichotomy hn with h|h <;> rw [h] <;> decide
    · have hs : j ∈ Nat.smoothNumbers k := by
        by_contra hs
        exact hR (mem_filter.mpr ⟨hj,hz,hs⟩)
      rw [ite_eq_right hz,ite_eq_right hR,(quadraticChar_one_iff_isSquare hn).2 (smooth_isSquare hs hk)]
      norm_num
  have h := sum_le_sum (s := range (N+1)) hp
  have hR : (range (N+1)).filter (fun j ↦ j ∈ R) = R := by
    ext j
    exact mem_filter.trans ⟨And.right, fun hj ↦ ⟨(mem_filter.mp hj).1,hj⟩⟩
  simp only [sum_sub_distrib, ← mul_sum, sum_boole, hR] at h
  have hz : ∑ j ∈ range (N+1), (if j = 0 then (0:ℤ) else 1) = N := by
    rw [sum_range_succ', Finset.sum_congr rfl (g := fun _ ↦ (1 : ℤ)) (by simp)]
    simp
  rw [hz] at h
  have H := Nat.roughNumbersUpTo_card_le N k
  change R.card ≤ _ at H
  exact le_trans (by gcongr) h

end RokickiConstant.QuadraticCharacterShift
#print axioms RokickiConstant.QuadraticCharacterShift.prefix_lower
