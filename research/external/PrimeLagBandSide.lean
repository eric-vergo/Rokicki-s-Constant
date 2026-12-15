/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagBandSide
import research.external.PrimeLagBandRate

/-! # One-sided signed fourth moments at actual odd prime anchors -/

namespace RokickiConstant.MarkedMoments.Lag.Band

theorem sideFourthLaw_proof : sideFourthLaw :=
  sideFourth_of_rate (anchorRate_proof 4 le_rfl)

end RokickiConstant.MarkedMoments.Lag.Band
#print axioms RokickiConstant.MarkedMoments.Lag.Band.sideFourthLaw_proof
