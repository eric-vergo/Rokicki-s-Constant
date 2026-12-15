/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeTemplateBudget
import research.PrimeTemplatePeriod
import research.PrimeTemplateGrid
import research.external.PrimeLagNearLinear

/-! # Distance of the prime bits from every short-period word -/

namespace RokickiConstant.MarkedMoments.Lag.Template

theorem budgetLaw_proof : budgetLaw :=
  budgetLaw_of_even lagProgressions_proof Band.evenInput_proof

theorem periodicLaw_proof : periodicLaw := periodicLaw_of_budget budgetLaw_proof

theorem gridLaw_proof : gridLaw := gridLaw_of_periodic periodicLaw_proof

end RokickiConstant.MarkedMoments.Lag.Template

#print axioms RokickiConstant.MarkedMoments.Lag.Template.budgetLaw_proof
#print axioms RokickiConstant.MarkedMoments.Lag.Template.periodicLaw_proof
#print axioms RokickiConstant.MarkedMoments.Lag.Template.gridLaw_proof
