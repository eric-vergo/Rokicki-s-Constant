/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.GapCarryShiu
import research.external.Shiu

/-! # Unconditional existence of congruence exits for the modular gap criterion -/

namespace RokickiConstant.External

/-- For each required dyadic length there are genuine run exits beyond
every index. The subsequent weighted-gap estimate is an additional input. -/
theorem exists_late_dyadic_prime_run_exit (L : ℕ) (hL : 2 ≤ L) (N : ℕ) :
    ∃ n, N ≤ n ∧ GapCarry.runExit n L :=
  GapCarry.exists_late_runExit L hL (shiuHypothesis (by positivity)) N

end RokickiConstant.External
