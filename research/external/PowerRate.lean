/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PowerRate
import research.external.ProportionalGrid

/-! # Uniform exponent one and root limits for the original constant -/

namespace RokickiConstant.Stammer

theorem powerRateLaw_proof : powerRateLaw :=
  powerRate_of_proportionalGrid proportionalGridLaw_proof

theorem movingGridRateLaw_proof : movingGridRateLaw :=
  movingGridRate_of_rate powerRateLaw_proof

theorem fixedPowerRateLaw_proof : fixedPowerRateLaw :=
  fixedPowerRate_of_moving movingGridRateLaw_proof

end RokickiConstant.Stammer

#print axioms RokickiConstant.Stammer.powerRateLaw_proof
#print axioms RokickiConstant.Stammer.movingGridRateLaw_proof
#print axioms RokickiConstant.Stammer.fixedPowerRateLaw_proof
