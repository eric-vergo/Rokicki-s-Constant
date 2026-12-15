/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagAssemble

/-! # The main term of a signed one-sided test at a prime anchor -/

open Finset Real
namespace RokickiConstant.MarkedMoments.Lag
open PrimeTupleSelberg

theorem mainWindowLaw_proof : mainWindowLaw := by
  obtain ⟨C,hc,h⟩ := mainPairLaw_proof
  obtain ⟨D,hd,h'⟩ := lossMoments_proof 17
  refine ⟨C*D,by positivity,fun R H ↦ ?_⟩
  have hh := one_log_nonneg R
  have hs : 0 ≤ C*(1 + log R + (1 + log H)^2) := by positivity
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (h' H) hs).trans_eq (by ring))
  rw [mul_sum]
  refine sum_le_sum fun a ha ↦ ?_
  obtain ⟨h₁,h₂⟩ := h R H a (mem_Ioc.mp ha).1 (mem_Ioc.mp ha).2
  have ht (w : ℝ) : turnRe a * w ≤ |w| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (turn_abs_le _) (abs_nonneg w)).trans_eq (one_mul _)
  simp_rw [mul_assoc (turnRe a),← mul_sum]
  rw [← add_sum_erase _ _ ha]
  refine (ht _).trans ((abs_add_le ..).trans ?_)
  rw [abs_mul]
  refine (add_le_add ((mul_le_mul_of_nonneg_right (turn_abs_le _) (abs_nonneg _)).trans
    ((one_mul _).trans_le h₁)) h₂).trans_eq ?_
  ring

end RokickiConstant.MarkedMoments.Lag
#print axioms RokickiConstant.MarkedMoments.Lag.mainWindowLaw_proof
