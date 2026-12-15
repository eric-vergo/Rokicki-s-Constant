/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagHighWindowSplit
import research.PrimeLagBandCenter

/-! # The prime anchor and the two signed sides -/

open Finset Real
namespace RokickiConstant.MarkedMoments.Lag.Band.High

open Filter
variable {r : ℕ}

theorem test_prime (hr : 2 ≤ r) {n p : ℕ} (hp : p ∈ intervalPrimes (oddPrime n) (oddPrime (2*n))) :
    test (level r n) 20 p = test (level r n) 20 1 := by
  obtain ⟨hi,hp⟩ := mem_filter.mp hp
  have h₁ := (short_level hr n).trans_lt ((shell_start n).trans_le (mem_Ico.mp hi).1)
  rw [test_expand,test_expand]
  refine sum_congr rfl fun s hs ↦ prod_congr rfl fun q hq ↦ ?_
  have hu := selected_sub hs hq
  have hv := all_prime _ hu
  have hl := (mem_Icc.mp (mem_filter.mp hu).1).2.trans_lt h₁
  have hn : ¬q ∣ p := fun h ↦ hl.ne ((Nat.dvd_prime hp).mp h |>.resolve_left hv.ne_one)
  rw [first_local hv,localTerm,if_neg hn]
  rfl

theorem center_mass (hr : 2 ≤ r) :
    ∀ᶠ n : ℕ in atTop, ∀ p ∈ intervalPrimes (oddPrime n) (oddPrime (2*n)),
      test (level r n) 20 p ^ (2*r) ≤ (43 * exp 2)^(2*r) * (log n)^(2*r) := by
  filter_upwards [levelLaw_proof hr,log_top.eventually_ge_atTop 1] with n hy hl p hp
  have h₁ := hy.1
  obtain ⟨C,_,h⟩ := primeTestMassLaw_proof
  have h₂ : 0 ≤ test (level r n) 20 1 :=
    (div_nonneg (log_nonneg (by exact_mod_cast (show 1 ≤ level r n by omega))) (by norm_num)).trans
      (h _ h₁).1
  rw [test_prime hr hp,← mul_pow]
  refine pow_le_pow_left₀ h₂ ((test_one_le (by omega : 1 ≤ level r n) 20).trans ?_) _
  rw [Nat.cast_pow,Real.log_pow]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left hl (exp_pos 2).le,
    mul_le_mul_of_nonneg_left hy.2.2.2 (exp_pos 2).le]


theorem three_even (r : ℕ) (a b c : ℝ) :
    (a+b+c)^(2*r) ≤ 3^(2*r)*(a^(2*r)+b^(2*r)+c^(2*r)) := by
  have hn (x : ℝ) : 0 ≤ x^(2*r) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
  have he (x : ℝ) : |x|^(2*r) = x^(2*r) := by rw [pow_mul,sq_abs,pow_mul]
  let m := max |a| (max |b| |c|)
  have hm : |a+b+c| ≤ 3*m := by
    have ha : |a| ≤ m := le_max_left _ _
    have hb : |b| ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
    have hc : |c| ≤ m := le_trans (le_max_right _ _) (le_max_right _ _)
    linarith only [abs_add_le a b,abs_add_le (a+b) c,ha,hb,hc]
  rw [← he (a+b+c)]
  refine (pow_le_pow_left₀ (abs_nonneg _) hm _).trans ?_
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  unfold m
  rcases max_choice |a| (max |b| |c|) with h|h
  · rw [h,he]
    linarith only [hn b,hn c]
  rw [h]
  rcases max_choice |b| |c| with h|h <;> rw [h,he] <;> linarith only [hn a,hn b,hn c]

theorem window_bound {n H p t : ℕ}
    (hp : p ∈ intervalPrimes (oddPrime n) (oddPrime (2*n))) (ht : t < H)
    (hh : H ≤ oddPrime n) (hc : test (level r n) 20 p ^ (2*r) ≤ (43*exp 2)^(2*r) * (log n)^(2*r)) :
    windowTest n H (level r n) 20 (p+t)^(2*r) ≤ (scale n)^(2*r) * (3^(2*r) *
      (side r n (H-t-1) false p ^ (2*r) + (43*exp 2)^(2*r)*(log n)^(2*r) + side r n t true p ^ (2*r))) := by
  have hm : p % 4 = 1 ∨ p % 4 = 3 := by
    obtain ⟨hi,hp⟩ := mem_filter.mp hp
    have hlp : 2 < p := (show 2 < oddPrime 0 by rw [oddPrime_zero]; decide).trans_le
      ((oddPrime_strictMono.monotone (Nat.zero_le n)).trans (mem_Ico.mp hi).1)
    have ho := hp.eq_two_or_odd.resolve_left hlp.ne'
    omega
  have h₁ : turnIm p ^ (2*r) = 1 := by rw [pow_mul]; rcases hm with h|h <;> norm_num [turnIm,h]
  rw [split_window hp hm ht hh,mul_pow,mul_pow,h₁,mul_one]
  have hs : 0 ≤ scale n := by unfold scale testScale; positivity
  refine mul_le_mul_of_nonneg_left ((three_even r ..).trans ?_) (by positivity)
  gcongr

end RokickiConstant.MarkedMoments.Lag.Band.High
