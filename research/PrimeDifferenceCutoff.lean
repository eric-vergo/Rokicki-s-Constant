/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeMovingTuple
import research.PrimeTripleMoment

/-! # Discarding prime pairs with an unusually large divisor factor -/

open Finset Real Filter
namespace RokickiConstant.PrimeTupleSelberg
open PNT GapCarry PrimeGapDensity

theorem shell_tuple_bound (r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ T : Finset ℕ, T.card = r+1 →
      (primeCount (fun p ↦ ∀ t ∈ T, (p+t).Prime) (allPrime (3*N)) : ℝ) * log N^r ≤
        C * N * ∏ d ∈ differences T, tripleLoss d := by
  obtain ⟨C,hC,ht⟩ := movingTupleLaw_proof (r+1) (by omega)
  refine ⟨6*C, by positivity, ?_⟩
  have hm : StrictMono allPrime := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hu : Tendsto (fun n : ℕ ↦ allPrime (3*n)) atTop atTop :=
    hm.tendsto_atTop.comp (tendsto_atTop_mono (f := id) (fun n ↦ by simp only [id_eq]; omega)
      tendsto_id)
  filter_upwards [hu.eventually ht, prime_at_triple, eventually_gt_atTop 1] with
    N hN hX hn T hc
  have hx := log_pos (show 1 < (N:ℝ) by exact_mod_cast hn)
  have hle : log N ≤ log (allPrime (3*N)) := log_le_log (by positivity)
    (Nat.cast_le.mpr ((show N ≤ 3*N by omega).trans (hm.id_le _)))
  have hw : 0 ≤ ∏ d ∈ differences T, tripleLoss d :=
    prod_nonneg fun _ hd ↦ zero_le_one.trans (one_le_tripleLoss (difference_pos hd))
  apply le_of_mul_le_mul_right _ hx
  rw [mul_assoc, ← pow_succ]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le hle _)
    (Nat.cast_nonneg _)).trans ((hN T hc).trans ?_)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hX hC.le) hw).trans_eq (by ring)

private theorem pair_differences {d : ℕ} (hd : 0 < d) :
    differences {0,d} = {d} := by
  ext e
  constructor
  · intro he
    have hp := difference_pos he
    obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp (mem_erase.mp he).2
    simp only [mem_product, mem_insert, mem_singleton] at hxy
    simp only [mem_singleton]
    omega
  · intro he
    rw [mem_singleton] at he
    subst e
    simpa using difference_mem (T := {0,d}) (by simp) (by simp) hd

/-- At least one large-loss difference from this prime to a later prime. -/
def badAnchor (H : ℕ) (R : ℝ) (p : ℕ) : Prop :=
  ∃ d ∈ Ioc 0 H, R < tripleLoss d ∧ (p+d).Prime

theorem bad_anchor_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ H : ℕ, ∀ R : ℝ, 0 < R →
      (primeCount (badAnchor H R) (allPrime (3*N)) : ℝ) * (R * log N) ≤ C * N * H := by
  classical
  obtain ⟨C,hC,hp⟩ := shell_tuple_bound 1
  obtain ⟨A,hA,hm⟩ := tripleLoss_second
  refine ⟨C*A, by positivity, ?_⟩
  filter_upwards [hp, eventually_gt_atTop 1] with N hN hn H R hR
  have hx := log_pos (show 1 < (N:ℝ) by exact_mod_cast hn)
  let S := (Ioc 0 H).filter fun d ↦ R < tripleLoss d
  let X := allPrime (3*N)
  let P (d p : ℕ) := (p+d).Prime
  have he : badAnchor H R = fun p ↦ ∃ d ∈ S, P d p := by
    funext p
    simp [badAnchor, S, P, and_assoc]
  rw [he]
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (primeCount_exists_le S P X))
    (by positivity : 0 ≤ R*log N)).trans ?_
  rw [Nat.cast_sum, sum_mul]
  have hs (d) (hd : d ∈ S) :
      (primeCount (P d) X:ℝ) * (R*log N) ≤ C*N * tripleLoss d ^ 2 := by
    have hpos := (mem_Ioc.mp (mem_filter.mp hd).1).1
    have ht := hN {0,d} (by simp [Ne.symm hpos.ne'])
    rw [pair_differences hpos, prod_singleton, pow_one] at ht
    have he' : primeCount (fun n ↦ ∀ t ∈ ({0,d} : Finset ℕ), (n+t).Prime) X =
        primeCount (P d) X := by simp [primeCount,P]
    rw [he'] at ht
    rw [mul_comm R, ← mul_assoc]
    exact (mul_le_mul ht (mem_filter.mp hd).2.le hR.le (by
      have := zero_le_one.trans (one_le_tripleLoss hpos)
      positivity)).trans_eq (by ring)
  refine (sum_le_sum hs).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left
    ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ ↦ sq_nonneg _)).trans (hm H)) (by positivity : 0 ≤ C*N)).trans_eq (by ring)

end RokickiConstant.PrimeTupleSelberg
