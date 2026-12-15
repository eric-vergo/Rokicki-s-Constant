/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagBandCollect
import research.PrimeLagBandPulse

/-! # The same finite sum at the prime anchors and at complete unit classes -/

open Finset
namespace RokickiConstant.MarkedMoments.Lag.Band
variable {k y : ℕ}

noncomputable def tupleWeight (y : ℕ) (d : Fin k → ℕ) := ∏ i, divWeight y (d i)

theorem tuple_bound (hy : 2 ≤ y) {d : Fin k → ℕ} (hd : d ∈ tupleModuli y k) :
    |tupleWeight y d| ≤ euler (allPrimes y)^k := by
  rw [tupleWeight,Finset.abs_prod]
  simpa using Finset.prod_le_prod (s := univ)
    (fun i _ ↦ abs_nonneg (divWeight y (d i))) (fun i _ ↦
      (divisorExpansion_proof y hy).2 _ (Fintype.mem_piFinset.mp hd i))

theorem test_tuple (hy : 2 ≤ y) (a : Fin k → ℕ) (u : ℕ) :
    ∏ i, test y 20 (u+a i) = ∑ d ∈ tupleModuli y k,
      tupleWeight y d * (if ∀ i, d i ∣ u+a i then 1 else 0) := by
  simp_rw [(divisorExpansion_proof y hy).1]
  rw [prod_univ_sum]
  refine sum_congr rfl fun d _ ↦ ?_
  rw [prod_mul_distrib,Fintype.prod_boole]
  by_cases h : ∀ i, d i ∣ u+a i <;> simp [tupleWeight,h]

theorem anchor_expand (hy : 2 ≤ y) (a : Fin k → ℕ) :
    anchorMean y a = ∑ d ∈ tupleModuli y k,
      tupleWeight y d * pulseMean (period (allPrimes y)) a d := by
  unfold anchorMean average
  simp_rw [test_tuple hy]
  rw [sum_comm,Finset.sum_div]
  exact sum_congr rfl fun _ _ ↦ by rw [← mul_sum,div_eq_mul_inv,mul_assoc]; rfl

theorem clipped_expansion (hy : 2 ≤ y) (Y Z i : ℕ) :
    clipped y Y Z i = ∑ d ∈ moduli y,
      divWeight y d * (if i ∈ Ico Y Z ∧ d ∣ i then 1 else 0) := by
  by_cases hi : i ∈ Ico Y Z
  · simpa only [clipped,hi,if_true,true_and] using (divisorExpansion_proof y hy).1 i
  simp [clipped,hi]

theorem prime_expand (hy : 2 ≤ y) (Y Z : ℕ) (right : Bool) (a : Fin k → ℕ) :
    ∑ p ∈ intervalPrimes Y Z, ∏ i, clipped y Y Z (offset right p (a i)) =
      ∑ d ∈ tupleModuli y k, tupleWeight y d * pulseCount Y Z right a d := by
  simp_rw [clipped_expansion hy,prod_univ_sum]
  rw [sum_comm]
  refine sum_congr rfl fun d _ ↦ ?_
  simp only [prod_mul_distrib,Fintype.prod_boole,← mul_sum]
  rw [pulseCount,← sum_boole]
  refine congrArg (tupleWeight y d * ·) (sum_congr rfl fun p _ ↦ ?_)
  by_cases h : ∀ i, offset right p (a i) ∈ Ico Y Z ∧ d i ∣ offset right p (a i) <;> simp [h]

end RokickiConstant.MarkedMoments.Lag.Band
