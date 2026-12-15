/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeWordSixScale
import research.external.PrimeWordShell

/-! # Three extra frequent words in shells of the actual prime digits -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Words
open Switch Template

private theorem six_counts : sixEscapeLaw ∧ sixLimitLaw := by
  obtain ⟨K,c,hK,hc,he⟩ := uniform_lead
  exact six_of_pairs (budgetLaw_of_even lagProgressions_proof Band.evenInput_proof)
    primeLagNearLinearLaw_proof hK hc he

theorem sixEscapeLaw_proof : sixEscapeLaw := six_counts.1

theorem sixLimitLaw_proof : sixLimitLaw := six_counts.2

theorem sixAbundanceLaw_proof : sixAbundanceLaw := six_abundance_of_limit sixLimitLaw_proof

#print sixEscapeLaw
#print sixLimitLaw
#print sixAbundanceLaw

end RokickiConstant.MarkedMoments.Lag.Words

#print axioms RokickiConstant.MarkedMoments.Lag.Words.deterministic_from
#print axioms RokickiConstant.MarkedMoments.Lag.Words.rare_bounds_of_card
#print axioms RokickiConstant.MarkedMoments.Lag.Words.dichotomy_of_marked
#print axioms RokickiConstant.MarkedMoments.Lag.Words.count_of_dichotomy
#print axioms RokickiConstant.MarkedMoments.Lag.Words.gamma_range
#print axioms RokickiConstant.MarkedMoments.Lag.Words.extension_card
#print axioms RokickiConstant.MarkedMoments.Lag.Words.ends
#print axioms RokickiConstant.MarkedMoments.Lag.Words.six_card
#print axioms RokickiConstant.MarkedMoments.Lag.Words.six_seed
#print axioms RokickiConstant.MarkedMoments.Lag.Words.lift_list
#print axioms RokickiConstant.MarkedMoments.Lag.Words.six_marked
#print axioms RokickiConstant.MarkedMoments.Lag.Words.six_of_pairs
#print axioms RokickiConstant.MarkedMoments.Lag.Words.six_abundance_of_limit
#print axioms RokickiConstant.MarkedMoments.Lag.Words.sixEscapeLaw_proof
#print axioms RokickiConstant.MarkedMoments.Lag.Words.sixLimitLaw_proof
#print axioms RokickiConstant.MarkedMoments.Lag.Words.sixAbundanceLaw_proof
