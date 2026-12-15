/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeWordLift
import research.PrimeWordScale

/-! # Two fixed pair counts give three extra frequent words -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Words
open Switch Template

private theorem adjacent_of_pairs (hp : primeLagNearLinearLaw) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ n : ℕ in atTop,
      ∀ d : ℕ, 0 < d → d ≤ 2 → ∀ a : ℕ, a ≤ 1 → b*n ≤ (lagCount n d a:ℝ) := by
  obtain ⟨b,hb,h⟩ := hp 1 zero_lt_one
  refine ⟨b/4,by positivity,?_⟩
  filter_upwards [h 1 zero_le_one,log_top.eventually_ge_atTop 2]
    with n hn hl d hd hd' a ha
  have hd₂ : (d:ℝ) ≤ 2 := by exact_mod_cast hd'
  have ht := hn d hd (by rw [Real.rpow_one]; exact hd₂.trans hl) a ha
  rw [show (1:ℝ)+1 = 2 by norm_num,Real.rpow_two] at ht
  have hh : (d:ℝ)^2 ≤ 4 := by nlinarith [Nat.cast_nonneg (α := ℝ) d]
  linarith only [ht,mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) (lagCount n d a))]

theorem six_of_pairs (h : budgetLaw) (hp : primeLagNearLinearLaw)
    {K c : ℝ} (hK : 1 ≤ K) (hc : 0 < c)
    (he : ∀ᶠ n : ℕ in atTop, ∀ i ≤ 3*n, |Switch.lead i| ≤ K*n*exp (-c * sqrt (log n))) :
    sixEscapeLaw ∧ sixLimitLaw := by
  obtain ⟨b₀,h₀,hs⟩ := h 1 zero_lt_one
  obtain ⟨b₁,h₁,ht⟩ := adjacent_of_pairs hp
  let b := min b₀ b₁
  have hb : 0 < b := lt_min h₀ h₁
  have hu (A : ℝ) (hA : 0 ≤ A) :
      ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 3 ≤ k → (k:ℝ) ≤ (log n)^A →
        (∀ S : Finset (Fin k → Fin 2), S.card ≤ k+2 →
          exp (c/2*sqrt (log n)) ≤ (misses n k S:ℝ)) ∧
        ((2:ℝ)^k ≤ n * exp (-(2*(c/2))*sqrt (log n)) →
          k+3 ≤ (frequent n k (exp (c/2*sqrt (log n)))).card) := by
    filter_upwards [he,ht,hs (A+1) (by positivity),log_top.eventually_ge_atTop 4,
      scale (A+1) K b (c/2) (zero_lt_one.trans_le hK) hb (by positivity),eventually_gt_atTop 0]
      with n he' ht' hs' hl hv hn k hk hL
    let p := 2*(k+2)
    have hP : (p:ℝ) ≤ (log n)^(A+1) := by
      rw [Real.rpow_add_one (by linarith : log n ≠ 0)]
      refine le_trans (b := (k:ℝ)*4) ?_
        (mul_le_mul hL hl (by norm_num) ((Nat.cast_nonneg _).trans hL))
      exact_mod_cast (show p ≤ k*4 by unfold p; omega)
    have hm : k+2 ≤ p := by unfold p; omega
    have hg := hs' (k+2) (by omega) ((Nat.cast_le.mpr hm).trans hP) 0
    rw [show (1:ℝ)+1 = 2 by norm_num] at hg
    simp only [Real.rpow_two] at hg
    have hz := rate_sq c n
    have hh : ∀ i ≤ 3*n, |Switch.lead i| ≤ K*n / (exp (c/2*sqrt (log n)))^2 := by
      rw [hz,div_eq_mul_inv,← Real.exp_neg,← neg_mul]
      exact he'
    have hj : ∀ S : Finset (Fin k → Fin 2), S.card ≤ k+2 → ∀ q : ℕ,
        2*(K*n / (exp (c/2*sqrt (log n)))^2) < q →
        b*n ≤ (p:ℝ)^2 * ((marked (bad n k S) ((q+1)*p)).card:ℝ) := by
      intro S hS q hq
      refine six_marked hk hS hq hh (fun d hd hd' a ha ↦ ?_) (fun f hf ↦ ?_)
      · exact (mul_le_mul_of_nonneg_right (min_le_right b₀ b₁) (Nat.cast_nonneg _)).trans
          (ht' d hd hd' a ha)
      · exact (mul_le_mul_of_nonneg_right (min_le_left b₀ b₁) (Nat.cast_nonneg _)).trans (hg f hf)
    have hT : 1 ≤ exp (c/2*sqrt (log n)) := Real.one_le_exp_iff.mpr (by positivity)
    have hx := count_of_dichotomy hn (by omega : 0 < k) hm (by omega) hK hT hh
      (fun S hS ↦ dichotomy_of_marked hn (by omega) hT hh (hj S hS) (hv p hP))
    rw [hz,div_eq_mul_inv (n:ℝ),← Real.exp_neg,← neg_mul] at hx
    rwa [show 2*(c/2) = c by ring]
  constructor
  · refine ⟨c/2,by positivity,fun A hA ↦ ?_⟩
    filter_upwards [hu A hA] with n hn k hk hl using (hn k hk hl).1
  · refine ⟨c/2,by positivity,?_⟩
    filter_upwards [hu 2 (by norm_num),lengths (show 0 < c/2 by positivity)]
      with n hn hl k hk hL using (hn k hk (hl k hL)).2 hL

theorem six_abundance_of_limit (h : sixLimitLaw) : sixAbundanceLaw := by
  obtain ⟨c,hc,ht⟩ := h
  refine ⟨c,hc,fun γ _ hγ ↦ ?_⟩
  filter_upwards [ht,gamma_range c γ hγ] with n hn hh k hk hl using hn k hk (hl.trans hh)

end RokickiConstant.MarkedMoments.Lag.Words
