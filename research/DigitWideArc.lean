/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.DigitBoundary
import research.DigitFourierTargets

/-! # A lower limit for arc shares on wider scales -/

open Filter Topology Real MeasureTheory
namespace RokickiConstant

theorem wideArcLaw_proof : wideArcLaw := by
  intro w hw c hc
  have ht := (tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atTop).div_const π
  rw [show π / 2 / π = 1 / 2 by field_simp] at ht
  obtain ⟨T,hcT,hT⟩ := ((ht.eventually (lt_mem_nhds hc)).and (eventually_ge_atTop 0)).exists
  filter_upwards [(digitArcLaw_proof T hT).eventually (lt_mem_nhds hcT),
    tendsto_atTop.mp hw T, self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (by norm_num : (0:ℝ)<1))] with r hc' h hr' hr
  change r < 1 at hr'
  change 0 < r at hr
  have hle := (le_div_iff₀ (sub_pos.mpr hr')).mp h
  apply lt_of_lt_of_le hc'
  apply div_le_div_of_nonneg_right
  · exact intervalIntegral.integral_mono_interval (neg_le_neg hle)
      (neg_le_self (mul_nonneg hT (sub_nonneg.mpr hr'.le))) hle
      (ae_of_all _ fun x ↦ sq_nonneg _)
      (((radial_continuous hr.le hr').norm.pow 2).intervalIntegrable _ _)
  · exact intervalIntegral.integral_nonneg (neg_le_self pi_pos.le) fun _ _ ↦ sq_nonneg _

end RokickiConstant

#print axioms RokickiConstant.wideArcLaw_proof
