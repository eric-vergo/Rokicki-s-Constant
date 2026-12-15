/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeWordGain
import research.external.PrimeWordShell

/-! # Local opposite returns in the actual prime digits -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Words
open Switch Template

theorem returnLaw_proof : returnLaw := by
  obtain ⟨K,c,hK,hc,he⟩ := uniform_lead
  exact returns_of_discrepancy (budgetLaw_of_even lagProgressions_proof Band.evenInput_proof)
    hK hc he

theorem loopEscape_of_loopLaw (hl : loopLaw) : loopEscapeLaw :=
  escape_of_returns hl returnLaw_proof

theorem loopLimit_of_loopLaw (hl : loopLaw) : loopLimitLaw :=
  limit_of_returns hl returnLaw_proof

theorem rootAbundance_of_loopLaw (hl : loopLaw) : rootAbundanceLaw :=
  root_of_limit (loopLimit_of_loopLaw hl)

#print loopLaw
#print oppositeIn
#print returnLaw
#print loopEscapeLaw
#print loopLimitLaw
#print rootAbundanceLaw

end RokickiConstant.MarkedMoments.Lag.Words

#print axioms RokickiConstant.MarkedMoments.Lag.Words.height_span
#print axioms RokickiConstant.MarkedMoments.Lag.Words.same_run
#print axioms RokickiConstant.MarkedMoments.Lag.Words.visit_span
#print axioms RokickiConstant.MarkedMoments.Lag.Words.visits_card
#print axioms RokickiConstant.MarkedMoments.Lag.Words.visit_budget
#print axioms RokickiConstant.MarkedMoments.Lag.Words.marked_return
#print axioms RokickiConstant.MarkedMoments.Lag.Words.returns_of_discrepancy
#print axioms RokickiConstant.MarkedMoments.Lag.Words.loop_obstruction
#print axioms RokickiConstant.MarkedMoments.Lag.Words.root_gain
#print axioms RokickiConstant.MarkedMoments.Lag.Words.returnLaw_proof
#print axioms RokickiConstant.MarkedMoments.Lag.Words.loopEscape_of_loopLaw
#print axioms RokickiConstant.MarkedMoments.Lag.Words.loopLimit_of_loopLaw
#print axioms RokickiConstant.MarkedMoments.Lag.Words.rootAbundance_of_loopLaw
