/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeBinaryWords

/-! # Changing finitely many initial terms or their number -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Binary

variable {y z : ℕ → Fin 2} {a b : ℕ}

private theorem short (z : ℕ → Fin 2) (i d : ℕ) :
    |lead z (i+d) - lead z i| ≤ d := by
  rw [lead, sum_range_add, lead, add_sub_cancel_left]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hs (j : ℕ) : |sign z (i+j)| = 1 := by unfold sign; split <;> norm_num
  simp [hs]

theorem lead_diff (he : ∀ i, y (a+i) = z (b+i)) (i : ℕ) :
    |lead y i - lead z i| ≤ 2*((a:ℝ)+b) := by
  have hs : lead y (i+a) - lead y a = lead z (i+b) - lead z b := by
    rw [Nat.add_comm i a, Nat.add_comm i b]
    simp only [lead,sum_range_add,add_sub_cancel_left,sign,he]
  have h₁ := abs_le.mp (short y i a)
  have h₂ := abs_le.mp (short z i b)
  have h₃ := abs_le.mp (short y 0 a)
  have h₄ := abs_le.mp (short z 0 b)
  simp only [zero_add, show lead y 0 = 0 by simp [lead], show lead z 0 = 0 by simp [lead],
    sub_zero] at h₃ h₄
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem leadLaw_of_tail (he : ∀ i, y (a+i) = z (b+i)) (hl : leadLaw z) : leadLaw y := by
  obtain ⟨K,c,hK,hc,h⟩ := hl
  let D := 2*((a:ℝ)+b)
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨(1+D)*K,c,one_le_mul_of_one_le_of_one_le (by linarith) hK,hc,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with n hn hn₀ i hi
  have h₁ : |lead z 1| = 1 := by rw [lead,sum_range_one,sign]; split <;> norm_num
  have ht := mul_le_mul_of_nonneg_left (h₁.symm.le.trans (hn 1 (by omega))) hD
  have hd : |lead y i - lead z i| ≤ D := lead_diff he i
  have hi' := abs_le.mp (hn i hi)
  exact abs_le.mpr ⟨by linarith [abs_le.mp hd],by linarith [abs_le.mp hd]⟩

/-- Use the same cost function and shell. A shift only enlarges the
permitted additive error on each subinterval by a fixed amount. -/
theorem budget_of_tail (he : ∀ i, y (a+i) = z (b+i)) {n P : ℕ} {f : ℕ → ℝ}
    (hf : budget y n P f) : budget z n (P+a+b) f := by
  refine ⟨hf.1,fun i j hi hij hj ↦ ?_⟩
  have h := hf.2 i j hi hij hj
  rw [sum_Ico_eq_sub _ hij] at h ⊢
  change |lead y j - lead y i| ≤ _ at h
  change |lead z j - lead z i| ≤ _
  push_cast
  have h₁ := abs_le.mp (lead_diff he i)
  have h₂ := abs_le.mp (lead_diff he j)
  exact abs_le.mpr ⟨by linarith [abs_le.mp h],by linarith [abs_le.mp h]⟩

theorem budgetLaw_of_tail (he : ∀ i, y (a+i) = z (b+i)) (hb : budgetLaw z) : budgetLaw y := by
  intro A hA
  obtain ⟨d,B,hd,hB,h⟩ := hb (A+1) (by linarith)
  refine ⟨d,B,hd,hB,?_⟩
  have ht : Tendsto (fun n : ℕ ↦ log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h,ht.eventually_ge_atTop (1+a+(b:ℝ))] with n hn hL P hp hl f hf
  refine hn (P+a+b) (by omega) ?_ f (budget_of_tail he hf)
  change 1+(a:ℝ)+b ≤ log n at hL
  have h₁ : 1 ≤ (P:ℝ) := by exact_mod_cast hp
  rw [Real.rpow_add (by linarith : 0 < log n), Real.rpow_one]
  push_cast
  refine le_trans ?_ (mul_le_mul hl hL (by positivity) (by linarith))
  nlinarith

theorem wordLaw_of_tail (he : ∀ i, y (a+i) = z (b+i)) (hl : leadLaw z) (hb : budgetLaw z) :
    wordLaw y :=
  wordLaw_of_inputs (leadLaw_of_tail he hl) (budgetLaw_of_tail he hb)

end RokickiConstant.MarkedMoments.Lag.Binary

#print axioms RokickiConstant.MarkedMoments.Lag.Binary.wordLaw_of_tail
