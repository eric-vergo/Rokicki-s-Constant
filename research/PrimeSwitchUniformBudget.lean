/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeSwitchUniformMean
import research.PrimeSwitchUniformCharge

/-! # The finite common-weight budget -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Switch.Affine
open Template Stammer

private theorem grid_weight_le (P q : ℕ) (u : ℤ) :
    ∑ k ∈ range P, rootGridDigit u q k ≤ P := by
  simpa using sum_le_card_nsmul (range P) (rootGridDigit u q) 1 (by
    intro k _
    unfold rootGridDigit
    omega)

theorem uniformBudgetLaw_proof : uniformBudgetLaw := by
  intro n P M D h B hP hM hD _ hh _ hB hd u hu hw y hy a ha
  let W := ∑ k ∈ range P, rootGridDigit u (M*D) k
  let μ := ((P:ℝ) - 2*W)/P
  let f (i : ℕ) := |step P i - μ|
  have hm : |μ| ≤ 1 := by
    have ht : (W:ℝ) ≤ P := Nat.cast_le.mpr (grid_weight_le _ _ _)
    unfold μ
    rw [abs_div,abs_of_pos (by positivity : (0:ℝ)<P),
      div_le_iff₀ (by positivity),one_mul,abs_le]
    constructor <;> linarith only [ht,Nat.cast_nonneg (α := ℝ) W]
  have hb : budget n P μ f := shifted_budget n hP hm
  refine ⟨μ,f,hb,mul_div_cancel₀ _ (by positivity : (P:ℝ) ≠ 0),?_⟩
  let S := exceptional y n P h
  have h₁ : ∑ i ∈ Ico n (2*n), f i ≤ ∑ i ∈ Ico n (2*n), if i ∈ S then (2:ℝ) else 0 := by
    refine sum_le_sum fun i hi ↦ ?_
    split
    · exact (hb.2.1 i).2
    rename_i hx
    obtain ⟨j,hj⟩ := template_block hP hM hD hB hd hu hy (clean hi hx)
    have ht : ∑ k ∈ range P, rokickiDigit (i+k) = W :=
      (sum_congr rfl fun k hk ↦ hj k (mem_range.mp hk)).trans (hw i j)
    unfold f
    rw [step_word,ht]
    simp [μ]
  rw [← sum_filter,sum_const,nsmul_eq_mul] at h₁
  have h₂ : (#{i ∈ Ico n (2*n) | i ∈ S} : ℝ) ≤
      4*P+(2*(count y n n h a:ℝ)+P)*(3*P) := by
    exact_mod_cast (card_le_card (show {i ∈ Ico n (2*n) | i ∈ S} ⊆ S from
      fun _ hi ↦ (mem_filter.mp hi).2)).trans (exceptional_card y n P h hh a ha)
  nlinarith only [h₁,h₂,Nat.cast_nonneg (α := ℝ) P,sq_nonneg (P:ℝ)]

end RokickiConstant.MarkedMoments.Lag.Switch.Affine
#print axioms RokickiConstant.MarkedMoments.Lag.Switch.Affine.uniformBudgetLaw_proof
