/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagPowerPrefixTargets
import research.external.PrimeLagPower

/-! # Lower density for each equal pair at each fixed positive lag -/

open Filter Real Finset
namespace RokickiConstant.MarkedMoments

theorem fixedLagPowerLaw_proof : fixedLagPowerLaw := by
  intro ε hε
  obtain ⟨c,hc,hs⟩ := primeLagPowerLaw_proof ε hε
  refine ⟨c/3,by positivity,fun d hd ↦ ?_⟩
  have ht : Tendsto (fun N : ℕ ↦ N/2) atTop atTop := by
    refine tendsto_atTop.2 fun k ↦ ?_
    filter_upwards [eventually_ge_atTop (2*k)] with n hn
    omega
  filter_upwards [ht.eventually (hs 1 zero_le_one),
    ht.eventually ((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (d:ℝ)),
    eventually_ge_atTop 2] with N hn hl hN a ha
  have hcard : lagCount (N/2) d a ≤
      #{i ∈ range (N-d) | rokickiDigit i = a ∧ rokickiDigit (i+d) = a} := by
    refine card_le_card (filter_subset_filter _ fun i hi ↦ mem_range.mpr ?_)
    have := mem_Ico.mp hi
    omega
  have hn' : (N:ℝ) ≤ 3 * ((N/2:ℕ):ℝ) := by exact_mod_cast (show N ≤ 3*(N/2) by omega)
  refine le_trans ?_ ((hn d hd (by simpa using hl) a ha).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcard) (by positivity)))
  linarith only [mul_le_mul_of_nonneg_left hn' hc.le]

end RokickiConstant.MarkedMoments
#print axioms RokickiConstant.MarkedMoments.fixedLagPowerLaw_proof
