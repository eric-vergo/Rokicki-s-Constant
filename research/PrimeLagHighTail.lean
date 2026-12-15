/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagHighLocal
import research.PrimeLagHighCap

/-! # Harmonic cost of a nonempty local label -/

open Finset Real
namespace RokickiConstant.MarkedMoments.Lag.Band.High
variable {k : ℕ}

variable {m p : ℕ} {B : Finset ℕ}

private theorem slots_card : (univ : Finset (Slots k)).card = 2^k := by
  simp [Slots,Fintype.card_finset]

theorem generic_scaled {f : Slots k → Label m → ℝ}
    (h₀ : f ∅ none = 1)
    (hf : ∀ I e, I ≠ ∅ ∨ e ≠ none → |f I e| ≤ coeffCost k/(p:ℝ)) :
    ∑ s, (if s = ∅ then 1 else 2:ℝ) * |f s none| ≤ 1 + slotCost k / (p:ℝ) := by
  have hc : 0 < coeffCost k := by unfold coeffCost; positivity
  refine le_trans (b := ∑ s : Slots k, ((if s = ∅ then 1 else 0:ℝ) + 2 * (coeffCost k/(p:ℝ)))) ?_ ?_
  · refine sum_le_sum fun s _ ↦ ?_
    by_cases h : s = ∅
    · simp only [h,h₀,if_true,abs_one,mul_one]
      exact le_add_of_nonneg_right (by positivity)
    simpa only [if_neg h,zero_add] using
      mul_le_mul_of_nonneg_left (hf s none (Or.inl h)) (by norm_num : (0:ℝ) ≤ 2)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,slots_card,sum_ite_eq',if_pos (mem_univ _)]
  unfold slotCost
  push_cast
  exact le_of_eq (by ring)

theorem label_cost {f : Slots k → Label m → ℝ} (e : Label m) {K : ℝ} (hk : slotCost k ≤ K)
    (h₀ : f ∅ none = 1)
    (hf : ∀ I e, I ≠ ∅ ∨ e ≠ none → |f I e| ≤ coeffCost k/(p:ℝ)) :
    ∑ s, |f s e| ≤ exp (slotCost k / (p:ℝ)) * (if e.isSome then K/p else 1) := by
  have hc : 0 < coeffCost k := by unfold coeffCost; positivity
  have hs : 0 < slotCost k := by unfold slotCost; positivity
  have he : 1 + slotCost k / (p:ℝ) ≤ exp (slotCost k / (p:ℝ)) := by
    rw [add_comm]; exact add_one_le_exp _
  cases e with
  | none =>
    simp only [Option.isSome_none,Bool.false_eq_true,if_false,mul_one]
    refine le_trans ?_ ((generic_scaled h₀ hf).trans he)
    refine sum_le_sum fun s _ ↦ le_mul_of_one_le_left (abs_nonneg _) ?_
    split <;> norm_num
  | some e =>
    simp only [Option.isSome_some,if_true]
    refine le_trans (sum_le_sum fun s _ ↦ hf s _ (Or.inr (by simp))) ?_
    rw [sum_const,nsmul_eq_mul,slots_card]
    have h₁ : 1 ≤ exp (slotCost k / (p:ℝ)) := (le_add_of_nonneg_right (by positivity)).trans he
    refine le_trans ?_ (le_mul_of_one_le_left (div_nonneg (by linarith : 0 ≤ K)
      (Nat.cast_nonneg p)) h₁)
    rw [← mul_div_assoc]
    push_cast
    unfold slotCost at hk
    exact div_le_div_of_nonneg_right (by nlinarith [show 0 ≤ (2:ℝ)^k * coeffCost k by positivity]) (Nat.cast_nonneg _)

noncomputable def bandCoeff (L : ℕ) (f : ↥B → Slots k → Label m → ℝ) (e : ↥B → Label m) :=
  ∑ t ∈ retained k B L, ∏ p, f p (t p) (e p)

theorem bandCoeff_cost (L : ℕ) (f : ↥B → Slots k → Label m → ℝ)
    (hf : ∀ p, f p ∅ none = 1)
    (hu : ∀ p I e, I ≠ ∅ ∨ e ≠ none → |f p I e| ≤ coeffCost k/(p.val:ℝ))
    (e : ↥B → Label m) {K : ℝ} (hk : slotCost k ≤ K) :
    |bandCoeff L f e| ≤ exp (∑ p : ↥B, slotCost k/(p.val:ℝ)) *
      ∏ p, if (e p).isSome then K/(p.val:ℝ) else 1 := by
  unfold bandCoeff
  refine (abs_sum_le_sum_abs ..).trans ?_
  simp only [Finset.abs_prod]
  refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ by positivity)) ?_
  rw [← Fintype.prod_sum (fun p I ↦ |f p I (e p)|),Real.exp_sum,← prod_mul_distrib]
  exact Finset.prod_le_prod (fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _)
    fun p _ ↦ label_cost (e p) hk (hf p) (hu p)

end RokickiConstant.MarkedMoments.Lag.Band.High
