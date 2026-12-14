/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PowerGrid
import research.external.PowerDenominator

/-! # Closed uniform grid exclusion at the full index length -/

namespace RokickiConstant.Stammer

theorem powerGridLaw_proof : powerGridLaw :=
  powerGrid_of_digit powerDigitLaw_proof

end RokickiConstant.Stammer

#print axioms RokickiConstant.Stammer.powerGridLaw_proof
