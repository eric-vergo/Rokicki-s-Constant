/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeShortTuple

/-! # A single exceptional-prime budget for a polylogarithmic window -/

open Finset Real
namespace RokickiConstant.GapCarry
open PrimeTupleSelberg

private theorem count_large_factors {D : ℕ} (hd : 0 < D) :
    (D.primeFactors.card:ℝ) ≤ 2*log D := by
  have hh : 2^D.primeFactors.card ≤ D := by
    refine le_trans ?_ (Nat.le_of_dvd hd D.prod_primeFactors_dvd)
    rw [← prod_const]
    exact prod_le_prod (fun p hp ↦ (Nat.mem_primeFactors.mp hp).1.two_le)
  have ht : (2:ℝ)^D.primeFactors.card ≤ D := by exact_mod_cast hh
  have hu := log_le_log (by positivity) ht
  rw [log_pow] at hu
  have hm : 1/2 ≤ log 2 := by
    linarith [one_sub_inv_le_log_of_pos (show (0:ℝ)<2 by norm_num)]
  linarith only [hu,mul_le_mul_of_nonneg_left hm
    (Nat.cast_nonneg D.primeFactors.card : (0:ℝ) ≤ D.primeFactors.card)]

theorem short_budget {x l : ℝ} (hx : 1 ≤ x) (hl : 200 ≤ l) (he : log x ≤ l)
    {T : Finset ℕ} (hc : (T.card:ℝ) ≤ 3*l^2) (ht : ∀ t ∈ T, (t:ℝ) ≤ l^4*x) :
    2*T.card^2 ≤ ⌊l^6⌋₊ ∧ 2*(∏ d ∈ differences T, d).primeFactors.card ≤ ⌊l^6⌋₊ := by
  have ha : 1 ≤ l := by linarith
  have hp := zero_lt_one.trans_le ha
  have hx' := zero_lt_one.trans_le hx
  have hw := pow_le_pow_left₀ (by positivity) hc 2
  let D := ∏ d ∈ differences T, d
  have hd : 0 < D := prod_pos fun _ hd ↦ difference_pos hd
  have hD : (D:ℝ) ≤ (l^4*x)^(differences T).card := by
    unfold D
    rw [Nat.cast_prod,← prod_const]
    refine prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) ?_
    intro d hd
    obtain ⟨⟨a,b⟩,hab,he⟩ := mem_image.mp (mem_erase.mp hd).2
    change a-b=d at he
    exact (Nat.cast_le.mpr (show d ≤ a by omega)).trans (ht a (mem_product.mp hab).1)
  have hs : (differences T).card ≤ T.card^2 :=
    (card_le_card (erase_subset ..)).trans (card_image_le.trans (by rw [card_product,sq]))
  have hn := log_le_log (by positivity) hD
  rw [log_pow,log_mul (by positivity) hx'.ne',log_pow] at hn
  have hb : log D ≤ 45*l^5 := by
    have hm : ((differences T).card:ℝ) ≤ (3*l^2)^2 := by
      refine le_trans ?_ hw
      exact_mod_cast hs
    have hu : ↑(4:ℕ)*log l+log x ≤ 5*l := by
      norm_num
      linarith [log_le_sub_one_of_pos hp]
    refine hn.trans ((mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)).trans
      ((mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ 5*l)).trans_eq ?_))
    ring
  have hu := mul_le_mul_of_nonneg_right hl (pow_nonneg hp.le 5)
  constructor
  · apply Nat.le_floor
    push_cast
    linarith only [hw,hu,pow_le_pow_right₀ ha (show 4 ≤ (5:ℕ) by decide),pow_nonneg hp.le 4]
  · apply Nat.le_floor
    push_cast
    linarith only [count_large_factors hd,hb,hu,pow_nonneg hp.le 5]

end RokickiConstant.GapCarry
