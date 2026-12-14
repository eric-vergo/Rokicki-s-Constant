/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.MeanProgressionTargets
import research.DivisorBudget
import research.ShellProgression

/-! # The short prime race from ordinary mean discrepancy bounds -/

open Finset Filter Topology

namespace RokickiConstant.MarkedMoments

private theorem double_budget (R B : ℕ) (F : ℕ → ℕ → ℝ) (hf : ∀ d e, 0 ≤ F d e) :
    divisorBudget R B (fun d ↦ divisorBudget R B (F d)) ≤
      (ramanujanMain R 1 0)^4 * ∑ d ∈ testModuli R B, ∑ e ∈ testModuli R B, F d e := by
  have hn (d : ℕ) : 0 ≤ divisorBudget R B (F d) :=
    sum_nonneg fun r _ ↦ mul_nonneg (abs_nonneg _)
      (sum_nonneg fun e _ ↦ mul_nonneg (abs_nonneg _) (hf d e))
  refine (divisorBudgetLaw_proof R B _ hn).trans ?_
  rw [show 4 = 2 + 2 from rfl, pow_add, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [mul_sum]
  exact sum_le_sum fun d _ ↦ divisorBudgetLaw_proof _ _ _ (hf d)

theorem meanProgressionLaw_proof : meanProgressionLaw := by
  intro H R B Y Z c w θ hH hp
  obtain ⟨hd, hb, δ, hδ, he⟩ := hp
  apply shellProgressionLaw_proof H R B Y Z c w θ hH
  refine ⟨hd, hb, δ, hδ, ?_⟩
  filter_upwards [he] with n hn h hh
  exact ⟨(divisorBudgetLaw_proof _ _ _ (fun _ ↦ abs_nonneg _)).trans (hn h hh).1,
    (double_budget _ _ _ (fun _ _ ↦ abs_nonneg _)).trans (hn h hh).2⟩

end RokickiConstant.MarkedMoments

#print axioms RokickiConstant.MarkedMoments.meanProgressionLaw_proof
