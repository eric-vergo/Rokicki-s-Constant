/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeWordCount
import research.PrimeLagScale

/-! # Square-root logarithmic savings across all short lengths -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Words
open Switch Template

theorem scale (A K b c : ℝ) (hK : 0 < K) (hb : 0 < b) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, (k:ℝ) ≤ (log n)^A →
      56*K*(k:ℝ)^4 < b*exp (c*sqrt (log n)) := by
  have ht := (tendsto_exp_mul_div_rpow_atTop (2*(A*4)) c hc).comp
    (tendsto_sqrt_atTop.comp log_top)
  filter_upwards [ht.eventually_gt_atTop (56*K/b),log_top.eventually_gt_atTop 0]
    with n hn hl k hk
  change 56*K/b < exp (c*sqrt (log n)) / (sqrt (log n))^(2*(A*4)) at hn
  rw [Real.rpow_mul (by positivity : 0 ≤ sqrt (log n)) 2 (A*4),Real.rpow_two,
    Real.sq_sqrt hl.le,Real.rpow_mul hl.le,show (4:ℝ) = (4:ℕ) by norm_num,Real.rpow_natCast] at hn
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hk 4)
    (by positivity : 0 ≤ 56*K)) ?_
  linarith only [(div_lt_div_iff₀ hb (by positivity)).mp hn]

theorem lengths {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
      (2:ℝ)^k ≤ n * exp (-(2*c) * sqrt (log n)) → (k:ℝ) ≤ (log n)^(2:ℝ) := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  filter_upwards [log_top.eventually_ge_atTop (1/log 2)] with n hn k hk
  have h : (2:ℝ)^k ≤ n := hk.trans (mul_le_of_le_one_right (Nat.cast_nonneg _)
    (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sqrt_nonneg _))))
  have ht := log_le_log (by positivity) h
  rw [log_pow] at ht
  rw [Real.rpow_two,sq]
  apply le_of_mul_le_mul_right _ hl
  refine ht.trans ?_
  rw [mul_assoc]
  exact le_mul_of_one_le_right ((by positivity : 0 ≤ 1/log 2).trans hn)
    ((div_le_iff₀ hl).mp hn)

theorem rate_sq (c : ℝ) (n : ℕ) :
    (exp (c/2*sqrt (log n)))^2 = exp (c*sqrt (log n)) := by
  rw [← exp_nat_mul]
  congr 1
  push_cast
  ring

theorem counts_of_discrepancy (h : budgetLaw) {K c : ℝ} (hK : 1 ≤ K) (hc : 0 < c)
    (he : ∀ᶠ n : ℕ in atTop, ∀ i ≤ 3*n, |Switch.lead i| ≤ K*n*exp (-c * sqrt (log n))) :
    escapeLaw ∧ nearLimitLaw := by
  obtain ⟨b,hb,hs⟩ := h 1 zero_lt_one
  have hu (A : ℝ) (hA : 0 ≤ A) :
      ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 0 < k → (k:ℝ) ≤ (log n)^A →
        (∀ S : Finset (Fin k → Fin 2), S.card ≤ k →
          exp (c/2*sqrt (log n)) ≤ (misses n k S:ℝ)) ∧
        ((2:ℝ)^k ≤ n * exp (-(2*(c/2))*sqrt (log n)) →
          k+1 ≤ (frequent n k (exp (c/2*sqrt (log n)))).card) := by
    filter_upwards [he,hs A hA,scale A K b (c/2) (zero_lt_one.trans_le hK) hb (by positivity),
      eventually_gt_atTop 0] with n he' ht hv hn k hk hL
    have ht' := ht k hk hL 0
    rw [show (1:ℝ)+1 = 2 by norm_num] at ht'
    simp only [Real.rpow_two] at ht'
    have hz := rate_sq c n
    have he'' : ∀ i ≤ 3*n, |Switch.lead i| ≤ K*n / (exp (c/2*sqrt (log n)))^2 := by
      rw [hz,div_eq_mul_inv,← Real.exp_neg,← neg_mul]
      exact he'
    have hx := count hn hk hK (Real.one_le_exp_iff.mpr (by positivity)) he'' ht' (hv k hL)
    rw [hz,div_eq_mul_inv (n:ℝ),← Real.exp_neg,← neg_mul] at hx
    rwa [show 2*(c/2) = c by ring]
  constructor
  · refine ⟨c/2,by positivity,fun A hA ↦ ?_⟩
    filter_upwards [hu A hA] with n hn k hk hl using (hn k hk hl).1
  · refine ⟨c/2,by positivity,?_⟩
    filter_upwards [hu 2 (by norm_num),lengths (show 0 < c/2 by positivity)]
      with n hn hl k hk hL using (hn k hk (hl k hL)).2 hL

theorem gamma_range (c γ : ℝ) (hγ : γ < 1) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^γ ≤ n * exp (-(2*c)*sqrt (log n)) := by
  filter_upwards [eventually_gt_atTop 0,log_top.eventually_ge_atTop 0,
    (tendsto_sqrt_atTop.comp log_top).eventually_ge_atTop (2*c/(1-γ))]
    with n hn' h₀ hs
  have hh := (div_le_iff₀ (by linarith : 0 < 1-γ)).mp hs
  change 2*c ≤ sqrt (log n) * (1-γ) at hh
  have hh' := mul_le_mul_of_nonneg_left hh (sqrt_nonneg (log n))
  rw [← mul_assoc _ _ (1-γ),← sq,Real.sq_sqrt h₀] at hh'
  rw [Real.rpow_def_of_pos (by positivity : (0:ℝ) < n)]
  nth_rw 2 [← Real.exp_log (by positivity : (0:ℝ) < n)]
  rw [← Real.exp_add]
  exact exp_monotone (by linarith)

theorem abundance_of_limit (h : nearLimitLaw) : abundanceLaw := by
  obtain ⟨c,hc,ht⟩ := h
  refine ⟨c,hc,fun γ _ hγ ↦ ?_⟩
  filter_upwards [ht,gamma_range c γ hγ] with n hn hh k hk hl using hn k hk (hl.trans hh)

end RokickiConstant.MarkedMoments.Lag.Words
