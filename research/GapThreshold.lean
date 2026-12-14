/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.GapThresholdTargets
import research.GapForecastWrap

/-! # Uncapped one-gap test with a common surcharge -/

open Finset
namespace RokickiConstant.GapCarry
open ErdosTailOrbit ErdosPrimeSeries

theorem thresholdCutoffLaw_proof : thresholdCutoffLaw := by
  intro q hq N L B hB
  let t (s : ℕ) : ℝ := ((2^L - q.den*s % 2^L : ℕ) : ℝ) / q.den
  have hp : 0 < (q.den:ℝ) := by exact_mod_cast q.pos
  refine ⟨t, fun s ↦ by unfold t; positivity, ?_⟩
  rw [← sum_terminal]
  refine sum_le_sum fun i _ ↦ ?_
  have ht : t (signature i L) = (carryResidue q.den i L : ℝ) / q.den := by
    unfold t signature carryResidue
    rw [Nat.mul_mod_mod]
  rw [ht]
  split_ifs with h
  · refine (add_le_add le_rfl (div_le_div_of_nonneg_left (by positivity) hp
      (Nat.cast_le.mpr hB))).trans ?_
    rw [← add_div, div_le_iff₀ hp]
    have hu := extendedCost_le_terminal hq i L 1
    rcases extendedCost_cases q.den i L 1 with h'|h'
    · have hv := extendedCost_gt q.den i L 1
      rw [pow_one, h'] at hv
      linarith [(div_lt_iff₀ hp).mp h]
    · linarith
  · rw [add_zero, div_le_iff₀ hp, mul_comm]
    exact residue_le_terminal hq i L

theorem thresholdCriterion_proof : thresholdCriterion := by
  rintro h ⟨q,hq⟩
  obtain ⟨N,L,B,hB,hw⟩ := h q.den q.pos
  obtain ⟨t,ht,hu⟩ := thresholdCutoffLaw_proof q hq N L B hB
  exact (hw t ht).not_ge hu

end RokickiConstant.GapCarry
