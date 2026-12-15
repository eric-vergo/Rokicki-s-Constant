/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeSwitchVariation

/-! # Separate the two directions and remove overhanging endpoint pairs -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Switch
open Template

private noncomputable def credit (a i : ℕ) : ℝ := if rokickiDigit i = a then 1 else 0

private noncomputable def account (a d i : ℕ) : ℝ := ∑ j ∈ range d, credit a (i+j)

private theorem incremental (d i a : ℕ) (ha : a ≤ 1) :
    cost d i ≤ 2*(if rokickiDigit i = a ∧ rokickiDigit (i+d) = 1-a then (1:ℝ) else 0) +
      (account a d (i+1) - account a d i) := by
  have h (j : ℕ) : credit a (i+1+j) = credit a (i+(j+1)) := by congr 1; omega
  unfold account
  rw [← sum_sub_distrib]
  simp_rw [h]
  rw [sum_range_sub (fun j ↦ credit a (i+j)),add_zero]
  have h₁ := rokickiDigit_le_one i
  have h₂ := rokickiDigit_le_one (i+d)
  unfold cost credit
  split_ifs <;> first | norm_num1; done | omega

theorem directed_cost {n d a : ℕ} (hn : d ≤ n) (ha : a ≤ 1) :
    ∑ i ∈ Ico n (2*n), cost d i ≤ 2*(directed n n d a : ℝ) + 3*d := by
  have h₁ : account a d (2*n-d) ≤ d := by
    simpa [account] using sum_le_card_nsmul (range d) (fun j ↦ credit a (2*n-d+j)) 1
      (fun j _ ↦ by unfold credit; split <;> norm_num)
  have h₂ : 0 ≤ account a d n :=
    sum_nonneg fun _ _ ↦ by unfold credit; split <;> norm_num
  have h₃ := sum_le_sum (s := Ico n (2*n-d)) fun i _ ↦ incremental d i a ha
  rw [sum_add_distrib,← mul_sum,sum_boole,sum_Ico_sub (account a d) (by omega : n ≤ 2*n-d)] at h₃
  have h₄ := sum_le_card_nsmul (Ico (2*n-d) (2*n)) (cost d) 1
    (fun i _ ↦ by unfold cost; split <;> norm_num)
  rw [Nat.card_Ico,show 2*n-(2*n-d) = d by omega,nsmul_eq_mul,mul_one] at h₄
  rw [← sum_Ico_consecutive (cost d) (by omega : n ≤ 2*n-d) (by omega : 2*n-d ≤ 2*n),
    directed,← two_mul n]
  linarith only [h₁,h₂,h₃,h₄,Nat.cast_nonneg (α := ℝ) d]

theorem transferLaw_proof : transferLaw := by
  intro n d hd hn a ha E he h
  refine ⟨_,smooth_budget n hd, (variation hd hn h).trans ?_⟩
  rw [add_assoc]
  exact mul_le_mul_of_nonneg_left (add_le_add_right (directed_cost hn ha) _) (by positivity)

end RokickiConstant.MarkedMoments.Lag.Switch
#print axioms RokickiConstant.MarkedMoments.Lag.Switch.directed_cost
#print axioms RokickiConstant.MarkedMoments.Lag.Switch.transferLaw_proof
