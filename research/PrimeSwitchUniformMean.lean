/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeSwitchUniformBlock
import research.PrimeSwitchAverage

/-! # A discrepancy budget centered at the common sign average -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Switch.Affine
open Template Stammer

theorem step_word (P i : ℕ) :
    step P i = ((P:ℝ) - 2*↑(∑ k ∈ range P, rokickiDigit (i+k))) / P := by
  have h (j : ℕ) : raceSign j = 1-2*(rokickiDigit j:ℝ) := by
    unfold raceSign rokickiDigit oddPrime
    split <;> norm_num
  rw [step_eq,lead,lead,sum_range_add,add_sub_cancel_left]
  simp only [h,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,mul_one,← mul_sum,Nat.cast_sum]

private theorem lead_bound (i k : ℕ) : |lead (i+k) - lead i| ≤ k := by
  rw [lead,lead,sum_range_add,add_sub_cancel_left]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa using sum_le_card_nsmul (range k) (fun j ↦ |raceSign (i+j)|) (1:ℝ) (by
    intro j _
    unfold raceSign
    split <;> norm_num)

private theorem mean_error {P : ℕ} (hp : 0 < P) (i : ℕ) :
    |smooth P i - lead i| ≤ P := by
  have he : smooth P i - lead i = (∑ j ∈ range P, (lead (i+j)-lead i))/P := by
    rw [smooth,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,sub_div,
      mul_div_cancel_left₀ _ (by positivity : (P:ℝ) ≠ 0)]
  rw [he,abs_div,abs_of_pos (by positivity : (0:ℝ)<P),div_le_iff₀ (by positivity)]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa using sum_le_card_nsmul (range P) (fun j ↦ |lead (i+j)-lead i|) (P:ℝ)
    (fun j hj ↦ (lead_bound i j).trans (Nat.cast_le.mpr (mem_range.mp hj).le))

theorem shifted_budget (n : ℕ) {P : ℕ} {μ : ℝ} (hp : 0 < P) (hm : |μ| ≤ 1) :
    budget n P μ (fun i ↦ |step P i - μ|) := by
  refine ⟨hm,fun i ↦ ⟨abs_nonneg _,?_⟩,?_⟩
  · have hi : |step P i| ≤ 1 := by
      rw [step_eq,abs_div,abs_of_pos (by positivity : (0:ℝ)<P),div_le_iff₀ (by positivity),one_mul]
      exact lead_bound _ _
    exact (abs_sub ..).trans (by linarith)
  intro a b _ hab _
  rw [sum_sub_distrib,sum_Ico_eq_sub raceSign hab]
  change |lead b - lead a - ∑ _i ∈ Ico a b, μ| ≤ _
  have hz := abs_sum_le_sum_abs (fun i ↦ step P i - μ) (Ico a b)
  have he : ∑ i ∈ Ico a b, step P i = smooth P b - smooth P a :=
    sum_Ico_sub (smooth P) hab
  rw [sum_sub_distrib,he,abs_le] at hz
  obtain ⟨ha,ha'⟩ := abs_le.mp (mean_error hp a)
  obtain ⟨hb,hb'⟩ := abs_le.mp (mean_error hp b)
  rw [abs_le]
  constructor <;> linarith only [ha,ha',hb,hb',hz.1,hz.2,Nat.cast_nonneg (α := ℝ) P]

end RokickiConstant.MarkedMoments.Lag.Switch.Affine
#print axioms RokickiConstant.MarkedMoments.Lag.Switch.Affine.step_word
#print axioms RokickiConstant.MarkedMoments.Lag.Switch.Affine.shifted_budget
