/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude (Anthropic)
-/
import research.ReplacementSectionThresholds
import research.external.ReplacementSectionFamily

/-! # A rational sum with independent sections and the sharp truncation error, unconditionally

This file is checked on Lean v4.33.0 against the public formal proof
`MaynardBFT.consecutive_primes` of the bounded-span theorem. It is not part of the project's
v4.36.0 build.

For every prefix length `N + 1` and every diverging allowance `h`, one sequence `x` satisfies all
of the following.

* It is strictly increasing, starts with the first `N + 1` primes and has
  `pₙ ≤ xₙ ≤ pₙ + min (h n) n`.
* It agrees with the primes modulo four everywhere, and eventually modulo every fixed modulus.
* Its weighted sum `q = ∑ xₙ / 2 ^ (n + 1)` is rational.
* Its sections from two bits on are jointly linearly independent with `1` over `ℚ`.
* Its sections converge to `q`, with error asymptotic to `2 ^ k / 2 ^ mₖ`, where `mₖ` counts the
  terms below `2 ^ k`.
-/

namespace RokickiConstant.External

/-- **A rational sum with independent sections and the sharp truncation error.** -/
theorem exists_rational_limit_independent_sharp_sections :
    ErdosResidueTargets.rationalLimitIndependentSharpSections :=
  ErdosResidueTargets.rationalLimitIndependentSharpSections_of_primeSections
    linearIndependent_erdos_bitSection

#print axioms exists_rational_limit_independent_sharp_sections
#print axioms ErdosResidueTargets.tendsto_threshold_div_count

end RokickiConstant.External
