/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeSwitchTargets

/-! # A moving average of prefix sums controls interval discrepancy -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Switch
open Template

noncomputable def smooth (d i : ℕ) : ℝ := (∑ j ∈ range d, lead (i+j)) / d

noncomputable def step (d i : ℕ) : ℝ := smooth d (i+1) - smooth d i

theorem lead_step (i : ℕ) : lead (i+1) = lead i + raceSign i := sum_range_succ _ _

private theorem lead_span (i j : ℕ) : |lead (i+j) - lead i| ≤ j := by
  unfold lead
  rw [sum_range_add,add_sub_cancel_left]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hs (x : ℕ) : |raceSign (i+x)| ≤ 1 := by unfold raceSign; split <;> norm_num
  simpa using sum_le_card_nsmul (range j) (fun x ↦ |raceSign (i+x)|) 1 (fun x _ ↦ hs x)

theorem step_eq (d i : ℕ) : step d i = (lead (i+d) - lead i)/d := by
  unfold step smooth
  rw [← sub_div,← sum_sub_distrib]
  have h (j : ℕ) : lead (i+1+j) = lead (i+(j+1)) := by congr 1; omega
  simp_rw [h]
  rw [sum_range_sub (fun j ↦ lead (i+j)),add_zero]

private theorem step_le {d : ℕ} (hd : 0 < d) (i : ℕ) : |step d i| ≤ 1 := by
  rw [step_eq,abs_div,abs_of_pos (by positivity : 0 < (d:ℝ)),div_le_iff₀ (by positivity),one_mul]
  exact lead_span i d

theorem smooth_le {i d : ℕ} (hd : 0 < d) {E : ℝ}
    (h : ∀ j < d, |lead (i+j)| ≤ E) : |smooth d i| ≤ E := by
  unfold smooth
  rw [abs_div,abs_of_pos (by positivity : 0 < (d:ℝ)),div_le_iff₀ (by positivity),mul_comm]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa using sum_le_card_nsmul (range d) (fun j ↦ |lead (i+j)|) E
    (fun j hj ↦ h j (mem_range.mp hj))

private theorem near {d : ℕ} (hd : 0 < d) (i : ℕ) : |lead i - smooth d i| ≤ d := by
  have he : smooth d i - lead i = (∑ j ∈ range d, (lead (i+j)-lead i))/d := by
    rw [smooth,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,sub_div,
      mul_div_cancel_left₀ _ (by positivity : (d:ℝ) ≠ 0)]
  rw [abs_sub_comm,he,abs_div,abs_of_pos (by positivity : 0 < (d:ℝ)),div_le_iff₀ (by positivity)]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa using sum_le_card_nsmul (range d) (fun j ↦ |lead (i+j)-lead i|) (d:ℝ)
    (fun j hj ↦ (lead_span i j).trans (Nat.cast_le.mpr (mem_range.mp hj).le))

theorem smooth_budget (n : ℕ) {d : ℕ} (hd : 0 < d) : budget n d 0 (fun i ↦ |step d i|) := by
  refine ⟨by norm_num,fun i ↦ ⟨abs_nonneg _,(step_le hd i).trans (by norm_num)⟩,?_⟩
  intro a b _ hab _
  simp only [sub_zero]
  rw [sum_Ico_eq_sub _ hab]
  change |lead b - lead a| ≤ _
  have hz := abs_sum_le_sum_abs (step d) (Ico a b)
  have he : ∑ i ∈ Ico a b, step d i = smooth d b - smooth d a :=
    sum_Ico_sub (smooth d) hab
  rw [he] at hz
  rw [abs_le] at hz ⊢
  obtain ⟨ha,ha'⟩ := abs_le.mp (near hd a)
  obtain ⟨hb,hb'⟩ := abs_le.mp (near hd b)
  constructor <;> linarith only [ha,ha',hb,hb',hz,Nat.cast_nonneg (α := ℝ) d]

end RokickiConstant.MarkedMoments.Lag.Switch
#print axioms RokickiConstant.MarkedMoments.Lag.Switch.smooth_budget
