/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.DyadicGridEscape
import research.external.DyadicPrimeDeficit
import research.external.DyadicPrimeRuns

/-! # Escape of odd parts along the convergents of Rokicki's constant -/

open Filter Real Topology

namespace RokickiConstant.Stammer

/-- On each fixed grid, the approximation error eventually exceeds every fixed positive
multiple of the reciprocal squared denominator, uniformly in the integer numerator. -/
theorem eventually_grid_error_gt_quadratic {q : ℕ} (hq : 0 < q) {K : ℝ} (hK : 0 < K) :
    ∀ᶠ n : ℕ in atTop, ∀ a : ℤ,
      K / ((q : ℝ) * 2 ^ n) ^ 2 < |rokickiConstant - a / ((q : ℝ) * 2 ^ n)| :=
  eventually_grid_error_gt_quadratic_of_deficit tendsto_dyadicPrimeDeficit_atTop
    dyadicPrimeRunLaw_proof hq hK

/-- The odd parts of the reduced denominators of the ordinary convergents tend to infinity. -/
theorem convergentOddPartEscape_proof : convergentOddPartEscape :=
  convergentOddPartEscape_of_deficit tendsto_dyadicPrimeDeficit_atTop dyadicPrimeRunLaw_proof

end RokickiConstant.Stammer

#print axioms RokickiConstant.Stammer.eventually_grid_error_gt_quadratic
#print axioms RokickiConstant.Stammer.convergentOddPartEscape_proof
