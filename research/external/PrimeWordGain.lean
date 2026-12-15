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

theorem sharpLoopEscapeLaw_proof : sharpLoopEscapeLaw :=
  sharp_escape_of_returns sharpLoopLaw_proof returnLaw_proof

theorem sharpLoopLimitLaw_proof : sharpLoopLimitLaw :=
  sharp_limit_of_returns sharpLoopLaw_proof returnLaw_proof

theorem sharpRootLimitLaw_proof : sharpRootLimitLaw :=
  sharp_root_of_limit sharpLoopLimitLaw_proof

theorem sharpRootAbundanceLaw_proof : sharpRootAbundanceLaw :=
  sharp_abundance_of_limit sharpRootLimitLaw_proof

#print sharpLoopLaw
#print sharpLoopEscapeLaw
#print sharpLoopLimitLaw
#print gain
#print sharpRootLimitLaw
#print sharpRootAbundanceLaw

end RokickiConstant.MarkedMoments.Lag.Words

#print axioms RokickiConstant.MarkedMoments.Lag.Words.loopEscapeLaw_proof
#print axioms RokickiConstant.MarkedMoments.Lag.Words.loopLimitLaw_proof
#print axioms RokickiConstant.MarkedMoments.Lag.Words.rootAbundanceLaw_proof
#print axioms RokickiConstant.MarkedMoments.Lag.Words.sharp_loop_obstruction
#print axioms RokickiConstant.MarkedMoments.Lag.Words.sharp_root_gain
#print axioms RokickiConstant.MarkedMoments.Lag.Words.sharpLoopEscapeLaw_proof
#print axioms RokickiConstant.MarkedMoments.Lag.Words.sharpLoopLimitLaw_proof
#print axioms RokickiConstant.MarkedMoments.Lag.Words.sharpRootLimitLaw_proof
#print axioms RokickiConstant.MarkedMoments.Lag.Words.sharpRootAbundanceLaw_proof
