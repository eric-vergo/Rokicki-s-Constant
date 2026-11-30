/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.FixedGridLoss
import research.external.DyadicPrimeRuns

/-! # Fixed-grid bounds from the localized prime sieve -/

open Filter Real

namespace RokickiConstant.Stammer

/-- Closed lower bound for the Nth-root lower limit on all fixed grids. -/
theorem quarterGridLaw_proof : quarterGridLaw := quarterGridLaw_of_runs dyadicPrimeRunLaw_proof

/-- The nearest error on the balanced thirds grid has lower root limit at least one quarter. -/
theorem quarter_le_liminf_thirds :
    1/4 ≤ liminf (fun n : ℕ ↦ |rokickiConstant - round (3*2^n*rokickiConstant) /
      (3*2^n)|^((n:ℝ)⁻¹)) atTop := by
  simpa using quarterGridLaw_proof 3 (by decide)

/-- A fixed denominator multiplier admits only finitely many superquadratic approximations
at any fixed exponent strictly greater than two. -/
theorem finite_fixed_grid_superquadratic_rokickiConstant {q : ℕ} (hq : 0<q) {ε : ℝ}
    (hε : 0<ε) :
    {z : ℕ × ℤ | |rokickiConstant - z.2/((q:ℝ)*2^z.1)| <
      ((q:ℝ)*2^z.1)^(-(2+ε))}.Finite :=
  finite_fixed_grid_superquadratic dyadicPrimeRunLaw_proof hq hε

end RokickiConstant.Stammer

#print axioms RokickiConstant.Stammer.quarterGridLaw_proof
#print axioms RokickiConstant.Stammer.quarter_le_liminf_thirds
#print axioms RokickiConstant.Stammer.finite_fixed_grid_superquadratic_rokickiConstant
