/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagHighOdd
import research.PrimeLagHighWindow

/-! # The anchor correction is uniformly small after clipping -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Band.High

private theorem center_control :
    ∀ᶠ n : ℕ in atTop, ∀ p ∈ intervalPrimes (oddPrime n) (oddPrime (2*n)),
      0 ≤ scale n * test (level 2 n) 20 p ∧ scale n * test (level 2 n) 20 p ≤ 86 * exp 2 := by
  filter_upwards [levelLaw_proof (by decide : 2 ≤ 2),scale_bound,
    log_top.eventually_ge_atTop 1] with n hy hs hl p hp
  have h₁ := hy.1
  have h₂ : 1 ≤ level 2 n := by omega
  obtain ⟨_,_,h⟩ := primeTestMassLaw_proof
  have hc : 0 ≤ scale n := by unfold scale testScale; positivity
  rw [test_prime (by decide) hp]
  refine ⟨mul_nonneg hc
    ((div_nonneg (log_nonneg (by exact_mod_cast h₂)) (by norm_num)).trans (h _ h₁).1),?_⟩
  refine le_trans (b := scale n * (43*exp 2*log n)) (mul_le_mul_of_nonneg_left ?_ hc) ?_
  · refine (test_one_le h₂ 20).trans ?_
    rw [Nat.cast_pow,Real.log_pow]
    push_cast
    linarith only [mul_le_mul_of_nonneg_left hl (exp_pos 2).le,
      mul_le_mul_of_nonneg_left hy.2.2.2 (exp_pos 2).le]
  change scale n * log n ≤ 2 at hs
  linarith only [mul_le_mul_of_nonneg_left hs (exp_pos 2).le]

private theorem center_shift {n H p t : ℕ}
    (hp : p ∈ intervalPrimes (oddPrime n) (oddPrime (2*n))) (ht : t < H) (hh : H ≤ oddPrime n) :
    let T := windowTest n H (level 2 n) 20
    turnIm p * T (p+t) = offCenter n H t p + scale n * test (level 2 n) 20 p ∧
      (turnIm p = 1 ∨ turnIm p = -1) := by
  intro T
  have hm : p % 4 = 1 ∨ p % 4 = 3 := by
    obtain ⟨hi,hp⟩ := mem_filter.mp hp
    have hlp : 2 < p := (show 2 < oddPrime 0 by rw [oddPrime_zero]; decide).trans_le
      ((oddPrime_strictMono.monotone (Nat.zero_le n)).trans (mem_Ico.mp hi).1)
    have ho := hp.eq_two_or_odd.resolve_left hlp.ne'
    omega
  have hs : turnIm p = 1 ∨ turnIm p = -1 := by
    rcases hm with h|h <;> simp [turnIm,h]
  refine ⟨?_,hs⟩
  unfold T offCenter
  rw [split_window hp hm ht hh]
  rcases hs with h|h <;> rw [h] <;> ring

theorem centerErrorLaw_proof : centerErrorLaw := by
  refine ⟨16*(86*exp 2),by positivity,?_⟩
  filter_upwards [center_control] with n he H hh u hu T
  have hp₀ : 0 ≤ u := (by positivity : 0 ≤ 16*(86*exp 2)).trans hu
  rw [residual_sum,offTail,weighted_even_sum,← sum_sub_distrib,mul_sum,mul_sum]
  refine sum_le_sum fun t ht ↦ ?_
  rw [← sum_sub_distrib,mul_sum,mul_sum]
  refine sum_le_sum fun p hp ↦ ?_
  obtain ⟨ha,hb⟩ := he p hp
  obtain ⟨h₁,h₂⟩ := center_shift hp (mem_range.mp ht) hh
  have h := trim_increment (x := offCenter n H t p) ha hb hu
  change turnIm p * T (p+t) = _ at h₁
  rw [← h₁] at h
  rcases h₂ with hpos|hneg
  · rw [hpos,one_mul] at h ⊢
    exact h
  rw [hneg,neg_one_mul,trim_neg hp₀] at h
  rw [hneg,neg_one_mul,neg_sub]
  change _ ≤ _ * _ ^ 4
  linarith only [h]

end RokickiConstant.MarkedMoments.Lag.Band.High
#print axioms RokickiConstant.MarkedMoments.Lag.Band.High.centerErrorLaw_proof
