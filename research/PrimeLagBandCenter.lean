/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagBandWindowSplit

/-! # The contribution at the prime anchor -/

open Finset Real Filter
namespace RokickiConstant.MarkedMoments.Lag.Band

theorem test_prime {n p : ℕ} (hp : p ∈ intervalPrimes (oddPrime n) (oddPrime (2*n))) :
    test (depth n) 20 p = test (depth n) 20 1 := by
  obtain ⟨hi,hp⟩ := mem_filter.mp hp
  have h₁ := (short_depth n).trans_lt ((shell_start n).trans_le (mem_Ico.mp hi).1)
  rw [test_expand,test_expand]
  refine sum_congr rfl fun s hs ↦ prod_congr rfl fun q hq ↦ ?_
  have hu := selected_sub hs hq
  have hv := all_prime _ hu
  have hl := (mem_Icc.mp (mem_filter.mp hu).1).2.trans_lt h₁
  have hn : ¬q ∣ p := fun h ↦ hl.ne ((Nat.dvd_prime hp).mp h |>.resolve_left hv.ne_one)
  rw [first_local hv,localTerm,if_neg hn]
  rfl

theorem center_mass :
    ∀ᶠ n : ℕ in atTop, ∀ p ∈ intervalPrimes (oddPrime n) (oddPrime (2*n)),
      test (depth n) 20 p ^ 4 ≤ (43 * exp 2)^4 * (log n)^4 := by
  filter_upwards [depthLaw_proof,log_top.eventually_ge_atTop 1] with n hy hl p hp
  have h₁ := hy.1
  obtain ⟨C,_,h⟩ := primeTestMassLaw_proof
  have h₂ : 0 ≤ test (depth n) 20 1 :=
    (div_nonneg (log_nonneg (by exact_mod_cast (show 1 ≤ depth n by omega))) (by norm_num)).trans
      (h _ h₁).1
  rw [test_prime hp,← mul_pow]
  refine pow_le_pow_left₀ h₂ ((test_one_le (by omega : 1 ≤ depth n) 20).trans ?_) _
  rw [Nat.cast_pow,Real.log_pow]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left hl (exp_pos 2).le,
    mul_le_mul_of_nonneg_left hy.2.2.2 (exp_pos 2).le]

theorem three_fourth (a b c : ℝ) : (a+b+c)^4 ≤ 27*(a^4+b^4+c^4) := by
  have h (x y z : ℝ) : (x+y+z)^2 ≤ 3*(x^2+y^2+z^2) := by
    linarith only [sq_nonneg (x-y),sq_nonneg (x-z),sq_nonneg (y-z)]
  have h₁ := pow_le_pow_left₀ (sq_nonneg _) (h a b c) 2
  rw [mul_pow] at h₁
  linarith only [h₁,h (a^2) (b^2) (c^2)]

theorem window_bound {n H p t : ℕ}
    (hp : p ∈ intervalPrimes (oddPrime n) (oddPrime (2*n))) (ht : t < H)
    (hh : H ≤ oddPrime n) (hc : test (depth n) 20 p ^ 4 ≤ (43*exp 2)^4 * (log n)^4) :
    windowTest n H (depth n) 20 (p+t)^4 ≤ (scale n)^4 * (27 *
      (rawSide n (H-t-1) false p ^ 4 + (43*exp 2)^4*(log n)^4 + rawSide n t true p ^ 4)) := by
  have hm : p % 4 = 1 ∨ p % 4 = 3 := by
    obtain ⟨hi,hp⟩ := mem_filter.mp hp
    have hlp : 2 < p := (show 2 < oddPrime 0 by rw [oddPrime_zero]; decide).trans_le
      ((oddPrime_strictMono.monotone (Nat.zero_le n)).trans (mem_Ico.mp hi).1)
    have ho := hp.eq_two_or_odd.resolve_left hlp.ne'
    omega
  have h₁ : turnIm p ^ 4 = 1 := by rcases hm with h|h <;> norm_num [turnIm,h]
  rw [split_window hp hm ht hh,mul_pow,mul_pow,h₁,mul_one]
  refine mul_le_mul_of_nonneg_left ((three_fourth ..).trans ?_) (by positivity)
  gcongr

end RokickiConstant.MarkedMoments.Lag.Band
