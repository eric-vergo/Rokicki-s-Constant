/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.GapMangoldtTargets
import research.PrimePairBand

/-! # A positive margin below the cost of an empty forward interval -/

open Finset Filter Real Topology
namespace RokickiConstant.GapCarry
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg vonMangoldt_apply_prime)

private theorem count_le_mangoldt {N n : ℕ} (hn : 0 < N) (hi : N ≤ n) {a : ℝ}
    (ha : 0 ≤ a) :
    (futureCount n a:ℝ) * log N ≤ a + ∑ h ∈ Icc 1 ⌊a⌋₊, (vonMangoldt (allPrime n + h) - 1) := by
  let S := Icc 1 ⌊a⌋₊
  have hS : (S.card:ℝ) ≤ a := by
    simpa [S, Nat.card_Icc] using Nat.floor_le ha
  have hm : StrictMono allPrime := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  calc
    _ = ∑ _ ∈ S.filter (fun h ↦ (allPrime n+h).Prime), log N := by
      rw [sum_const, nsmul_eq_mul]
      rfl
    _ ≤ ∑ h ∈ S.filter (fun h ↦ (allPrime n+h).Prime), vonMangoldt (allPrime n+h) := by
      refine sum_le_sum fun h hh ↦ ?_
      rw [vonMangoldt_apply_prime (mem_filter.mp hh).2]
      exact log_le_log (by positivity)
        (Nat.cast_le.mpr (hi.trans ((hm.id_le n).trans (Nat.le_add_right _ _))))
    _ ≤ ∑ h ∈ S, vonMangoldt (allPrime n+h) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ ↦ vonMangoldt_nonneg)
    _ ≤ _ := by
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]
      unfold S at *
      linarith

theorem weightedCount_le {N k : ℕ} (hn : 1 < N) (hk : 2 ≤ k) (b L : ℕ) :
    weightedCount b N L k (log N) * log N ≤
      intensityScale k * weightMass b N L k (log N) * log N + adaptiveCorrelation b N L k := by
  have hx := log_pos (show 1 < (N:ℝ) by exact_mod_cast hn)
  have hc : 0 ≤ intensityScale k := by
    apply sub_nonneg.mpr
    rw [div_le_iff₀ (by positivity), one_mul]
    exact le_self_pow₀ (by norm_num) (by omega)
  unfold weightedCount weightMass adaptiveCorrelation
  rw [sum_mul, mul_sum, sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun i hi ↦ ?_
  have ht := count_le_mangoldt (lt_trans Nat.zero_lt_one hn)
    ((mem_Ico.mp hi).1.trans (Nat.le_add_right i L)) (mul_nonneg hc hx.le)
  exact (show _ = _ from mul_assoc _ _ _).trans_le
    ((mul_le_mul_of_nonneg_left ht (intensityWeight_nonneg b i L k (log N))).trans_eq (by ring))

theorem adaptiveCriterion_proof : adaptiveCriterion := by
  intro h
  apply PrimeTupleSelberg.irrational_of_weighted_counts
  intro b hb
  apply ((h b hb).and_eventually (eventually_ge_atTop 2)).mono
  rintro k ⟨⟨L,δ,hδ,hL,hD,hh⟩,hk⟩
  refine ⟨L,δ,hδ,hL,hD,fun ε hε ↦ ?_⟩
  apply ((hh ε hε).and_eventually (eventually_gt_atTop 1)).mono
  rintro N ⟨hu,hn⟩
  have hx := log_pos (show 1 < (N:ℝ) by exact_mod_cast hn)
  apply le_of_mul_le_mul_right _ hx
  refine (weightedCount_le hn hk b (L N)).trans ((add_le_add le_rfl hu).trans_eq ?_)
  unfold intensityScale
  ring

end RokickiConstant.GapCarry
