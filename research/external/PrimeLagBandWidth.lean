/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagBandWidth
import research.external.PrimeLagBandWindow
import research.external.PrimeLagFourth

/-! # The remaining projection suffices for the improved equal-pair bound -/

namespace RokickiConstant.MarkedMoments.Lag.Band

theorem fourth_of_projection (hp : projectionLaw) : primeLagFourthLaw :=
  fourth_of_bands (input_of_window hp windowFourthLaw_proof)

end RokickiConstant.MarkedMoments.Lag.Band
#print axioms RokickiConstant.MarkedMoments.Lag.Band.fourth_of_projection
