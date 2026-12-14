/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.external.PrimeTwistMean
import research.QuarterFamily

/-! # Unconditional primitive mean for the two centered families -/

namespace RokickiConstant.MarkedMoments

theorem quarterFamilyLaw_proof : quarterFamilyLaw :=
  quarterFamily_of_primeTwistMean primeTwistMeanLaw_proof

end RokickiConstant.MarkedMoments

#print axioms RokickiConstant.MarkedMoments.quarterFamilyLaw_proof
