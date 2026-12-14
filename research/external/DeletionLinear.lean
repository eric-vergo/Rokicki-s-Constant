/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.DeletionLinear
import research.external.DyadicGridEscape

/-! # Unconditional polynomial exclusion and joint linear independence -/

namespace RokickiConstant.SparseDeletion

theorem deletionPolynomialLaw_proof : deletionPolynomialLaw :=
  deletionPolynomial_of_escape fun _ hq ↦ Stammer.eventually_grid_error_gt_quadratic hq zero_lt_one

theorem deletionLinearLaw_proof : deletionLinearLaw :=
  deletionLinear_of_polynomial deletionPolynomialLaw_proof

end RokickiConstant.SparseDeletion

#print axioms RokickiConstant.SparseDeletion.deletionPolynomialLaw_proof
#print axioms RokickiConstant.SparseDeletion.deletionLinearLaw_proof
