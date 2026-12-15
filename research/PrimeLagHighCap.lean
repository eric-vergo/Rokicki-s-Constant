/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagHighTargets

/-! # Uniform control of the truncation error at every order -/

open Finset Real
namespace RokickiConstant.MarkedMoments.Lag.Band.High
variable {k : ℕ}

private noncomputable def cost (s : Slots k) : ℝ := if s = ∅ then 1 else 2

private theorem cost_pos (s : Slots k) : 0 < cost s := by
  unfold cost
  split <;> norm_num

private theorem omitted {B : Finset ℕ} {L : ℕ} {t : ↥B → Slots k}
    (h : t ∉ retained k B L) : (2:ℝ)^L ≤ ∏ p, cost (t p) := by
  simp only [retained,mem_filter,mem_univ,true_and,not_forall,not_le] at h
  obtain ⟨i,hi⟩ := h
  refine (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hi.le).trans ?_
  rw [← prod_const,prod_filter]
  refine Finset.prod_le_prod (fun _ _ ↦ by split <;> norm_num) (fun p _ ↦ ?_)
  by_cases hp : i ∈ t p
  · simp [cost,hp,Finset.ne_empty_of_mem hp]
  simp only [hp,if_false,cost]
  split <;> norm_num

theorem capSlotsLaw_proof : capSlotsLaw k := by
  intro B L f u h
  let g (p : ↥B) (s : Slots k) := cost s * |f p s|
  have hg (p : ↥B) (s : Slots k) : 0 ≤ g p s :=
    mul_nonneg (cost_pos _).le (abs_nonneg _)
  have hs : (∑ t : ↥B → Slots k, ∏ p, g p (t p)) ≤ exp (∑ p, u p) := by
    rw [← Fintype.prod_sum g, Real.exp_sum]
    exact Finset.prod_le_prod (fun p _ ↦ sum_nonneg fun s _ ↦ hg p s)
      fun p _ ↦ (h p).trans ((add_comm _ _).trans_le (add_one_le_exp _))
  rw [abs_sub_comm,Fintype.prod_sum f,← sum_sdiff_eq_sub (subset_univ _),
    le_div_iff₀ (by positivity : (0:ℝ) < 2^L)]
  refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs ..) (by positivity)).trans ?_
  refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg (sdiff_subset (t := retained k B L))
    (fun t _ _ ↦ prod_nonneg fun p _ ↦ hg p (t p))).trans hs)
  rw [sum_mul]
  refine sum_le_sum fun t ht ↦ ?_
  simp only [g,prod_mul_distrib,Finset.abs_prod]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (omitted (mem_sdiff.mp ht).2)
    (prod_nonneg fun _ _ ↦ abs_nonneg _)

end RokickiConstant.MarkedMoments.Lag.Band.High
#print axioms RokickiConstant.MarkedMoments.Lag.Band.High.capSlotsLaw_proof
