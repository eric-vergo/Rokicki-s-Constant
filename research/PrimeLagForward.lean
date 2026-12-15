/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagTuples

/-! # Factorial moments of forward prime counts, at every physical width -/

open Finset Filter Real
namespace RokickiConstant.MarkedMoments
open PrimeTupleSelberg GapCarry PNT
namespace Lag

private def hit (S : Finset ℕ) (p : ℕ) : Prop := ∀ t ∈ insert 0 S, (p+t).Prime

open Classical in
private theorem choose_ahead (i H k : ℕ) :
    ((ahead i H).choose k : ℝ) =
      ∑ S ∈ (Icc 1 H).powersetCard k, if hit S (oddPrime i) then 1 else 0 := by
  rw [sum_boole, ahead, ← card_powersetCard]
  refine congrArg Nat.cast (congrArg card ?_)
  ext S
  simp only [mem_powersetCard,mem_filter,hit,forall_mem_insert,add_zero,
    prime_oddPrime,true_and]
  constructor
  · rintro ⟨hs,hc⟩
    exact ⟨⟨hs.trans (filter_subset _ _),hc⟩,fun t ht ↦ (mem_filter.mp (hs ht)).2⟩
  · rintro ⟨⟨hs,hc⟩,hp⟩
    exact ⟨fun t ht ↦ mem_filter.mpr ⟨hs ht,hp t ht⟩,hc⟩

open Classical in
private theorem hit_count (n : ℕ) (S : Finset ℕ) :
    (∑ i ∈ Ico n (2*n), if hit S (oddPrime i) then (1:ℝ) else 0) ≤
      primeCount (hit S) (allPrime (3*n)) := by
  rw [sum_boole, Nat.cast_le]
  unfold primeCount
  refine card_le_card_of_injOn oddPrime ?_ ?_
  · intro i hi
    obtain ⟨hi,hp⟩ := mem_filter.mp hi
    have := (mem_Ico.mp hi).2
    have hm : StrictMono allPrime := Nat.nth_strictMono Nat.infinite_setOfPred_prime
    simp only [coe_filter, Set.mem_ofPred_eq, mem_range]
    exact ⟨hm (by omega : i+1 < 3*n), prime_oddPrime _, hp⟩
  · exact oddPrime_strictMono.injective.injOn

end Lag

theorem forwardMoments_proof : forwardMoments := by
  classical
  intro k hk
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  obtain ⟨A,hA,h⟩ := shell_tuple_bound (k+1)
  obtain ⟨D,hD,hm⟩ := tuple_mean k
  refine ⟨A*D,by positivity,?_⟩
  filter_upwards [h,eventually_gt_atTop 1] with n hn hn' H
  have hl := log_pos (show 1 < (n:ℝ) by exact_mod_cast hn')
  simp_rw [Lag.choose_ahead, Nat.succ_eq_add_one]
  rw [sum_comm,sum_mul]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (hm H)
    (by positivity : 0 ≤ A * n)).trans_eq (by ring))
  rw [mul_sum]
  refine sum_le_sum fun S hs ↦ ?_
  have h₀ : 0 ∉ S := fun h ↦ (by have := (mem_Icc.mp ((mem_powersetCard.mp hs).1 h)).1; omega)
  have hc : (insert 0 S).card = k+1+1 := by
    rw [card_insert_of_notMem h₀,(mem_powersetCard.mp hs).2]
  exact (mul_le_mul_of_nonneg_right (Lag.hit_count n S)
    (pow_nonneg hl.le (k+1))).trans (hn _ hc)

end RokickiConstant.MarkedMoments
#print axioms RokickiConstant.MarkedMoments.forwardMoments_proof
