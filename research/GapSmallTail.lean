/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeTripleMoment
import research.GapWheelTargets

/-! # A quadratic bound on the frequency of small discounted tails -/

open Finset Filter Real
namespace RokickiConstant.GapCarry
open ErdosTailOrbit PrimeTupleSelberg

theorem two_le_futureCount {n : ℕ} {y : ℝ} (hy : gapTail n ≤ y) :
    2 ≤ futureCount n (4*y) := by
  have hm : StrictMono allPrime := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have h₁ := hm (show n < n+1 by omega)
  have h₂ := hm (show n+1 < n+2 by omega)
  have hspan := GapWheelTargets.spanBound_proof n 2 y hy
  have hu : allPrime (n+2) - allPrime n ≤ ⌊4*y⌋₊ := by
    apply Nat.le_floor
    rw [Nat.cast_sub (h₁.trans h₂).le]
    simpa only [allPrime, show (2:ℝ)^2 = 4 by norm_num] using hspan
  let d := allPrime (n+1) - allPrime n
  let e := allPrime (n+2) - allPrime n
  have hd : d ≠ e := by unfold d e; omega
  refine (card_pair hd).symm.le.trans ?_
  refine card_le_card ?_
  rw [insert_subset_iff, singleton_subset_iff]
  constructor
  · refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by unfold d; omega, by unfold d; omega⟩, ?_⟩
    change (allPrime n + (allPrime (n+1) - allPrime n)).Prime
    rw [Nat.add_sub_of_le h₁.le]
    exact Nat.prime_nth_prime _
  · refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by unfold e; omega, hu⟩, ?_⟩
    change (allPrime n + (allPrime (n+2) - allPrime n)).Prime
    rw [Nat.add_sub_of_le (h₁.trans h₂).le]
    exact Nat.prime_nth_prime _

theorem smallTailLaw_proof : smallTailLaw := by
  classical
  obtain ⟨C,hC,hm⟩ := factorialMomentLaw_proof
  refine ⟨8*C, by positivity, hm.mono ?_⟩
  intro N hN L hL y hy
  have hf := hN L hL (4*y) (by positivity)
  let P i := gapTail (i+L) ≤ y
  have hs : 2 * (((Ico N (2*N)).filter P).card : ℝ) ≤
      ∑ i ∈ Ico N (2*N), (futureCount (i+L) (4*y):ℝ) * (futureCount (i+L) (4*y) - 1 : ℝ) := by
    rw [← sum_boole, mul_sum]
    refine sum_le_sum fun i _ ↦ ?_
    split
    · rename_i hi
      have ht : (2:ℝ) ≤ futureCount (i+L) (4*y) := by exact_mod_cast two_le_futureCount hi
      nlinarith
    · rcases Nat.eq_zero_or_pos (futureCount (i+L) (4*y)) with he|he
      · simp [he]
      have ht : (1:ℝ) ≤ futureCount (i+L) (4*y) := by exact_mod_cast he
      nlinarith
  change (((Ico N (2*N)).filter P).card : ℝ) ≤ _
  rw [mul_div_assoc, mul_pow] at hf
  linarith only [hs.trans hf]

end RokickiConstant.GapCarry
