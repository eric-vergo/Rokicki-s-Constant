/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude (Anthropic), OpenAI Codex
-/
import research.CrossBaseRunGrowth
import research.external.PrimeDigitInputs

/-! # Power-of-two binary coefficients for the actual binary and sparse-base values

The prime-digit density `1 / 2` and the zero runs of every length, both from
`rokickiDigit_mean_and_zero_runs`, discharge the hypotheses of the run-growth obstructions.
-/

namespace RokickiConstant.External

/-- No relation `A + 2 ^ u ρ = m 2 ^ v F(2 ^ (-k))` with integer `A`, `k ≥ 2` and `m > 0` holds
for the actual prime digits. -/
theorem crossBase_positiveDyadicObstruction : CrossBase.positiveDyadicObstruction :=
  CrossBase.positiveDyadicObstruction_of_runs (by norm_num) rokickiDigit_mean_and_zero_runs.1
    rokickiDigit_mean_and_zero_runs.2

/-- No relation `A - 2 ^ u ρ = m 2 ^ v F(2 ^ (-k))` with integer `A`, `k ≥ 2`, `m > 0` and
`2 ^ k - 1 ∣ m` holds for the actual prime digits. -/
theorem crossBase_negativeDyadicObstruction : CrossBase.negativeDyadicObstruction :=
  CrossBase.negativeDyadicObstruction_of_runs (by norm_num) rokickiDigit_mean_and_zero_runs.1
    rokickiDigit_mean_and_zero_runs.2

#print axioms crossBase_positiveDyadicObstruction
#print axioms crossBase_negativeDyadicObstruction

end RokickiConstant.External
