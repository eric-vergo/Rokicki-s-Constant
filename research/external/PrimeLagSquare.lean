/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagSquare
import research.PrimeLagSixth
import research.external.PrimeLag

/-! # Actual prime projection and reduction to a weighted estimate -/

namespace RokickiConstant.MarkedMoments.Lag

theorem sixthProjection_proof : sixthProjection :=
  projection_of_progressions lagProgressions_proof

theorem square_of_weighted (h : weightedSquareLaw) : primeLagSquareLaw :=
  square_of_progressions lagProgressions_proof sixthProjection_proof h

end RokickiConstant.MarkedMoments.Lag
#print axioms RokickiConstant.MarkedMoments.Lag.sixthProjection_proof
#print axioms RokickiConstant.MarkedMoments.Lag.square_of_weighted
