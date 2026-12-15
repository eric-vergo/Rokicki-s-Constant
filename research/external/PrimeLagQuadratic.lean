/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.external.PrimeLagSquare
import research.PrimeLagCenter
import research.PrimeLagSideBound

/-! # Quadratic lag loss for the actual prime digits -/

namespace RokickiConstant.MarkedMoments
open Lag

theorem weightedErrorLaw_proof : weightedErrorLaw :=
  weightedError_of_progressions lagProgressions_proof

theorem sideSquareLaw_proof : sideSquareLaw :=
  sideSquare_of_errors weightedErrorLaw_proof

theorem weightedSquareLaw_proof : weightedSquareLaw :=
  weighted_of_side sideSquareLaw_proof

theorem primeLagSquareLaw_proof : primeLagSquareLaw :=
  square_of_weighted weightedSquareLaw_proof

end RokickiConstant.MarkedMoments
#print axioms RokickiConstant.MarkedMoments.weightedErrorLaw_proof
#print axioms RokickiConstant.MarkedMoments.sideSquareLaw_proof
#print axioms RokickiConstant.MarkedMoments.weightedSquareLaw_proof
#print axioms RokickiConstant.MarkedMoments.primeLagSquareLaw_proof
