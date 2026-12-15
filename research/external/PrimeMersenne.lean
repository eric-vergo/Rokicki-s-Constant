/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeMersenneHeight
import research.external.PrimeSwitchUniform

/-! # Uniform switch lower bounds for the Mersenne family -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Switch.Affine
open Template Stammer

theorem balancedTwoLaw_proof : balancedTwoLaw := balancedTwoLaw_of_orbit orbitSwitchLaw_proof

theorem mersenneHeightLaw_proof : mersenneHeightLaw :=
  mersenneHeightLaw_of_orbit orbitSwitchLaw_proof

#print mersenneWeightLaw
#print balancedTwoLaw
#print excessSwitchLaw
#print mersenneSwitchLaw
#print mersenneHeightLaw

end RokickiConstant.MarkedMoments.Lag.Switch.Affine
#print axioms RokickiConstant.MarkedMoments.Lag.Switch.Affine.balancedTwoLaw_proof
#print axioms RokickiConstant.MarkedMoments.Lag.Switch.Affine.mersenneHeightLaw_proof
