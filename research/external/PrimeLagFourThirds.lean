/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagBandProjection
import research.external.PrimeLagBandWidth
import research.external.PrimeLagBandRate

/-! # Uniform equal-pair counts at every polylogarithmic rank lag -/

namespace RokickiConstant.MarkedMoments

theorem Lag.Band.projectionLaw_proof : Lag.Band.projectionLaw :=
  Lag.Band.projection_of_anchor (Lag.Band.anchorRate_proof 1 (by decide))

theorem Lag.Band.parameterLaw_proof : Lag.Band.parameterLaw :=
  Lag.Band.works_of_window (by norm_num) (by decide) (by norm_num)
    (Lag.Band.retains_of_anchor (Lag.Band.anchorRate_proof 1 (by decide)))
    Lag.Band.windowFourthLaw_proof

theorem primeLagFourthLaw_proof : primeLagFourthLaw :=
  Lag.fourth_of_bands (Lag.Band.input_of_works (κ := 1/10000) (B := 140001)
    (by norm_num) (by decide) Lag.Band.parameterLaw_proof)

end RokickiConstant.MarkedMoments
#print axioms RokickiConstant.MarkedMoments.Lag.Band.projectionLaw_proof
#print axioms RokickiConstant.MarkedMoments.Lag.Band.parameterLaw_proof
#print axioms RokickiConstant.MarkedMoments.primeLagFourthLaw_proof
