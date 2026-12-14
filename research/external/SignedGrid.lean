/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.SignedGrid
import research.external.ProportionalGrid

/-! # Exclusion of weighted signed binary approximants to the original value -/

namespace RokickiConstant.Stammer

theorem signedGridLaw_proof : signedGridLaw :=
  signedGrid_of_proportional proportionalGridLaw_proof

end RokickiConstant.Stammer

#print axioms RokickiConstant.Stammer.signedGridLaw_proof
