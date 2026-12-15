/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.external.PrimeWordReturn
import research.PrimeWordLoop

/-! # A square-root gain in the number of frequent words of the prime stream -/

namespace RokickiConstant.MarkedMoments.Lag.Words

theorem loopEscapeLaw_proof : loopEscapeLaw := loopEscape_of_loopLaw loopLaw_proof

theorem loopLimitLaw_proof : loopLimitLaw := loopLimit_of_loopLaw loopLaw_proof

theorem rootAbundanceLaw_proof : rootAbundanceLaw := rootAbundance_of_loopLaw loopLaw_proof

end RokickiConstant.MarkedMoments.Lag.Words

#print axioms RokickiConstant.MarkedMoments.Lag.Words.loopEscapeLaw_proof
#print axioms RokickiConstant.MarkedMoments.Lag.Words.loopLimitLaw_proof
#print axioms RokickiConstant.MarkedMoments.Lag.Words.rootAbundanceLaw_proof
