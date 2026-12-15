/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeWordVisitBound
import research.PrimeWordScale

/-! # Opposite returns for each small list covering a late prime shell -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Words
open Switch Template

theorem returns_of_discrepancy (h : budgetLaw) {K c : ℝ} (hK : 1 ≤ K) (hc : 0 < c)
    (he : ∀ᶠ n : ℕ in atTop, ∀ i ≤ 3*n, |Switch.lead i| ≤ K*n*exp (-c * sqrt (log n))) :
    returnLaw := by
  obtain ⟨b,hb,hs⟩ := h 1 zero_lt_one
  have hK₀ := zero_lt_one.trans_le hK
  refine ⟨c/2,by positivity,fun A hA ↦ ?_⟩
  filter_upwards [he,hs A hA,scale A (2*K) b (c/2) (by positivity) hb (by positivity),
    eventually_gt_atTop 0] with n he' hu hv hn k hk hL
  let T := exp (c/2 * sqrt (log n))
  have hT : 1 ≤ T := Real.one_le_exp_iff.mpr (by positivity)
  have ht := zero_lt_one.trans_le hT
  have he'' : ∀ i ≤ 3*n, |Switch.lead i| ≤ K*n/T^2 := by
    unfold T
    rw [rate_sq,div_eq_mul_inv,← Real.exp_neg,← neg_mul]
    exact he'
  have hu' := hu k hk hL 0
  rw [show (1:ℝ)+1 = 2 by norm_num] at hu'
  simp only [Real.rpow_two] at hu'
  constructor
  · intro S hS hm
    have h₁ : 1 ≤ K*n/T^2 := by
      have hw : |Switch.lead 1| = 1 := by
        rw [Switch.lead,sum_range_one,raceSign]
        split <;> norm_num
      exact hw.symm.le.trans (he'' 1 (by omega))
    have h₂ : T ≤ K*n/T := by
      rw [le_div_iff₀ ht,← sq]
      simpa only [one_mul] using (le_div_iff₀ (by positivity : 0 < T^2)).mp h₁
    have hx : (bad n k S).card ≤ misses n k S + 1 := card_insert_le _ _
    have hy : ((bad n k S).card:ℝ) ≤ T+1 :=
      (Nat.cast_le.mpr hx).trans (by push_cast; exact add_le_add_left hm.le _)
    refine marked_return hn hk hS hT he'' hu' (hv k hL) (hy.trans (add_le_add_left h₂ _)) ?_
    have h₃ : 1 ≤ (k:ℝ) := by exact_mod_cast hk
    refine (Nat.cast_le.mpr (card_filter_le _ _)).trans (hy.trans ?_)
    linarith [le_mul_of_one_le_left ht.le h₃]
  · intro h₂k hS
    change (frequent n k T).card ≤ 2*k at hS
    obtain ⟨hx,hy⟩ := rare_bounds_of_card n k hk T ht.le hS
    refine marked_return hn hk hS hT he'' hu' (hv k hL) (hx.trans ?_) (hy.trans ?_)
    · refine add_le_add_left ((mul_le_mul_of_nonneg_right h₂k ht.le).trans ?_) _
      change (n:ℝ)/T^2*T ≤ K*n/T
      rw [show (n:ℝ)/T^2*T = n/T by field_simp]
      exact div_le_div_of_nonneg_right (le_mul_of_one_le_left (Nat.cast_nonneg _) hK) ht.le
    · push_cast
      exact le_of_eq (by ring)

end RokickiConstant.MarkedMoments.Lag.Words
