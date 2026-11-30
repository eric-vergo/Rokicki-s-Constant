/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.GrowingGrid
import research.external.DyadicGridEscape

/-! # Quantitative odd-part growth conditional on uniform prime clusters -/

namespace RokickiConstant.Stammer

/-- The local uniform cluster estimate from (6.26) of Maynard's *Dense clusters of primes
in subsets* is the sole analytic premise for a positive power of the double logarithm. -/
theorem polylogOddPartLaw_of_prime_window (h : uniformPrimeRunWindow) : polylogOddPartLaw :=
  polylogOddPartLaw_of_uniform_runs (growingRunWindowLaw_of_prime_window h dyadicPrimeDeficitLaw_proof)
    convergentOddPartEscape_proof

end RokickiConstant.Stammer

#print axioms RokickiConstant.Stammer.polylogOddPartLaw_of_prime_window
