/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagSplit
import research.PrimeLagSideScale

/-! # The center term and the two one-sided windows control the weighted square -/

open Finset Real Filter
open scoped ArithmeticFunction.Moebius
namespace RokickiConstant.MarkedMoments.Lag

private theorem ramanujan_at_prime {r p : ℕ} (hp : p.Prime) (hr : 0 < r) (hlt : r < p) :
    ramanujan r p = (μ r:ℝ) := by
  rw [ramanujan,sum_eq_single_of_mem 1 (Nat.one_mem_divisors.mpr hr.ne')]
  · simp
  intro d hd hn
  refine if_neg fun he ↦ ?_
  have h := (Nat.dvd_prime hp).mp he |>.resolve_left hn
  exact (Nat.le_of_dvd hr (Nat.dvd_of_mem_divisors hd)).not_gt (h ▸ hlt)

theorem test_at_prime {p R Y Z : ℕ} (c : ℝ) (hp : p ∈ intervalPrimes Y Z) (hr : R < Y) :
    divisorTest R 1 Y Z c p = c * ramanujanMain R 1 0 := by
  obtain ⟨hi,hp⟩ := mem_filter.mp hp
  rw [divisorTest,if_pos hi,ramanujanMain_zero]
  congr 1
  refine sum_congr rfl fun r h ↦ ?_
  obtain ⟨hu,hv⟩ := mem_Icc.mp (mem_filter.mp h).1
  rw [ramanujan_at_prime hp hu (lt_of_le_of_lt hv (hr.trans_le (mem_Ico.mp hi).1))]
  ring

theorem center_le {n R p : ℕ} (hn : 0 < n) (hl : 1 ≤ log n)
    (hs : testScale (oddPrime n) (oddPrime (2*n)) * log n ≤ 2)
    (hr : 0 < R) (hu : R ≤ sixth n)
    (hp : p ∈ intervalPrimes (oddPrime n) (oddPrime (2*n))) :
    (divisorTest R 1 (oddPrime n) (oddPrime (2*n))
      (testScale (oddPrime n) (oddPrime (2*n))) p)^2 ≤ (4*exp 2)^2 := by
  have hy : n < oddPrime n := by
    have := Nat.add_two_le_nth_prime (n+1)
    unfold oddPrime
    omega
  have h₁ := hu.trans ((sixth_le n).trans (cutoff_small hn))
  rw [test_at_prime _ hp (h₁.trans_lt hy)]
  have hc : 0 ≤ testScale (oddPrime n) (oddPrime (2*n)) := by unfold testScale; positivity
  obtain ⟨h₂,h₃⟩ := mass_bound hn hr hu hl
  refine pow_le_pow_left₀ (by positivity) ((mul_le_mul_of_nonneg_left h₃ hc).trans ?_) _
  linarith only [mul_le_mul_of_nonneg_left hs (exp_pos 2).le]

theorem test_bound {n H R p t : ℕ} (hn : 0 < n) (hl : 1 ≤ log n)
    (hs : testScale (oddPrime n) (oddPrime (2*n)) * log n ≤ 2)
    (hr : 0 < R) (hu : R ≤ sixth n) (hh : H ≤ oddPrime n) (ht : t < H)
    (hp : p ∈ intervalPrimes (oddPrime n) (oddPrime (2*n)))
    (hm : p % 4 = 1 ∨ p % 4 = 3) :
    signedTest n H R (p+t)^2 ≤ 3 * (side n (H-t-1) R false p ^ 2 +
      (4*exp 2)^2 + side n t R true p ^ 2) := by
  let A := side n (H-t-1) R false p
  let B := divisorTest R 1 (oddPrime n) (oddPrime (2*n))
    (testScale (oddPrime n) (oddPrime (2*n))) p
  let C := side n t R true p
  have ht' : turnIm p ^ 2 = 1 := by
    rcases hm with h|h <;> norm_num [turnIm,h]
  rw [split_test _ _ _ _ _ hp hm ht hh,mul_pow,ht',one_mul]
  change (A+B+C)^2 ≤ 3*(A^2 + (4*exp 2)^2 + C^2)
  have hc : B^2 ≤ (4*exp 2)^2 := center_le hn hl hs hr hu hp
  linarith only [sq_nonneg (A-B),sq_nonneg (A-C),sq_nonneg (B-C),hc]

theorem weighted_of_side (hv : sideSquareLaw) : weightedSquareLaw := by
  obtain ⟨C,hC,h⟩ := hv
  refine ⟨3*(C+(4*exp 2)^2+C),by positivity,fun A ↦ ?_⟩
  filter_upwards [h A,log_power_le (A*2+2),log_top.eventually_ge_atTop 257,
    eventually_gt_atTop 0,scale_bound] with n hu hw hl hn hs d hd hD R hr hR
  have hl' : 1 ≤ log n := by linarith
  have hh : lagWidth n d ≤ oddPrime n :=
    (show lagWidth n d ≤ n by exact_mod_cast (width_range hl hd hD).trans hw).trans
      (oddPrime_strictMono.id_le _)
  let H := lagWidth n d
  let P := intervalPrimes (oddPrime n) (oddPrime (2*n))
  have h₀ (t : ℕ) (ht : t ∈ range H) :
      ∑ p ∈ P, signedTest n H R (p+t)^2 ≤ 3 * (C+(4*exp 2)^2+C)*d^2*n := by
    have hu' (p : ℕ) (hp : p ∈ P) : p % 4 = 1 ∨ p % 4 = 3 := by
      obtain ⟨hi,hp⟩ := mem_filter.mp hp
      have hlp : 2 < p := (show 2 < oddPrime 0 by rw [oddPrime_zero]; decide).trans_le
        ((oddPrime_strictMono.monotone (Nat.zero_le n)).trans (mem_Ico.mp hi).1)
      have ho := hp.eq_two_or_odd.resolve_left hlp.ne'
      omega
    refine (sum_le_sum fun p hp ↦ test_bound hn hl' hs hr hR hh (mem_range.mp ht) hp
      (hu' p hp)).trans ?_
    rw [← mul_sum,sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul]
    have h₁ := hu d hd hD R hr hR (H-t-1) (by unfold H; omega) false
    have h₂ := hu d hd hD R hr hR t (mem_range.mp ht).le true
    have h₃ : (P.card:ℝ) ≤ (d:ℝ)^2*n := by
      unfold P
      rw [interval_count]
      exact le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_pow₀ (by exact_mod_cast hd))
    exact (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add h₁ (mul_le_mul_of_nonneg_right h₃ (sq_nonneg _))) h₂)
      (by norm_num : (0:ℝ) ≤ 3)).trans_eq (by ring)
  rw [weighted_sum_test]
  refine (sum_le_sum h₀).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,card_range]
  unfold H
  ring

end RokickiConstant.MarkedMoments.Lag
#print axioms RokickiConstant.MarkedMoments.Lag.weighted_of_side
