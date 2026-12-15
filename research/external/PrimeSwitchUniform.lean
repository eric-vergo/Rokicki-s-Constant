/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeSwitchUniformBias
import research.PrimeSwitchUniformScale
import research.PrimeSwitchUniformConcrete
import research.external.PrimeSwitchDigits

/-! # Unconditional common-weight applications to the original prime stream -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Switch.Affine
open Template Stammer

theorem uniformLaw_proof : uniformLaw :=
  uniformLaw_of_budget (budgetLaw_of_even lagProgressions_proof Band.evenInput_proof)

theorem biasedLaw_proof : biasedLaw := biasedLaw_of_progressions lagProgressions_proof

theorem orbitSwitchLaw_proof : orbitSwitchLaw := orbitSwitchLaw_of_uniform uniformLaw_proof

theorem concreteLaw_proof : concreteLaw := concreteLaw_of_uniform uniformLaw_proof

#print count
#print sameWeight
#print uniformBudgetLaw
#print uniformLaw
#print biasedLaw
#print orbitSwitchLaw
#print denseAt
#print sevenWeightLaw
#print concreteLaw

end RokickiConstant.MarkedMoments.Lag.Switch.Affine
#print axioms RokickiConstant.MarkedMoments.Lag.Switch.Affine.uniformLaw_proof
#print axioms RokickiConstant.MarkedMoments.Lag.Switch.Affine.biasedLaw_proof
#print axioms RokickiConstant.MarkedMoments.Lag.Switch.Affine.orbitSwitchLaw_proof
#print axioms RokickiConstant.MarkedMoments.Lag.Switch.Affine.concreteLaw_proof
