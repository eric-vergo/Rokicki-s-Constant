/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagBandTail
import research.PrimeLagBandSlots

/-! # The exact four-slot expansion with independent truncations -/

open Finset Real
namespace RokickiConstant.MarkedMoments.Lag.Band

theorem bandExpansionLaw_proof : bandExpansionLaw := by
  intro D _
  let K := 32768 + exp (32768 * D)
  have hK : 32768 ≤ K := le_add_of_nonneg_right (exp_pos _).le
  refine ⟨K,by unfold K; positivity,fun B hb hB L m σ hσ ↦ ?_⟩
  choose f he hf hu hg using fun p : ↥B ↦ slotLaw_proof p.val (hb _ p.property) m σ hσ
  have hc : exp (∑ p : ↥B, 32768/(p.val:ℝ)) ≤ K := by
    refine (exp_le_exp.mpr ?_).trans (b := exp (32768*D)) (le_add_of_nonneg_left (by norm_num))
    rw [sum_coe_sort B (fun p ↦ 32768/(p:ℝ))]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hB (by norm_num : (0:ℝ) ≤ 32768))
    rw [mul_sum]
    exact sum_le_sum fun p _ ↦ le_of_eq (by ring)
  refine ⟨bandCoeff L f,?_,?_,?_⟩
  · intro a
    rw [bandSlotsLaw_proof B hb L m σ a]
    simp_rw [he,Fintype.prod_sum]
    rw [sum_comm]
    refine sum_congr rfl fun e _ ↦ ?_
    simp only [bandCoeff,sum_mul,prod_mul_distrib]
  · intro e
    refine (bandCoeff_cost L f hf hu e hK).trans (mul_le_mul_of_nonneg_right hc ?_)
    refine prod_nonneg fun p _ ↦ ?_
    split
    · exact div_nonneg (by linarith) (Nat.cast_nonneg _)
    exact zero_le_one
  have h := capSlotsLaw_proof B L (fun p s ↦ f p s none)
    (fun p ↦ 32768/(p.val:ℝ)) (fun p ↦ generic_scaled (hf p) (hu p))
  simp_rw [hg] at h
  rw [prod_coe_sort B (fun p ↦ ((p:ℝ)/(p-1))^4 * (1-(m:ℝ)/(p-1)))] at h
  exact h.trans (div_le_div_of_nonneg_right hc (by positivity))

end RokickiConstant.MarkedMoments.Lag.Band
#print axioms RokickiConstant.MarkedMoments.Lag.Band.bandExpansionLaw_proof
