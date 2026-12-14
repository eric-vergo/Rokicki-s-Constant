/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.RaceShellTargets
import research.ShellExcursionTargets

/-! # A sufficient short-race mean square for uniform denominator growth -/

open Filter Real
namespace RokickiConstant.Stammer

open MarkedMoments

/-- The tested mean square is taken over all possible translates of the shell.
Only one width per shell is required. -/
def shellMeanSquare : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∃ H : ℕ, 0 < H ∧
    (oddPrime (2 * n) + H : ℝ) * (2 * exp (c * sqrt (log n))) ^ 2 < shellEnergy n H

/-- Conditional transfer from the two analytic inputs. -/
def shellDenominatorTransfer : Prop :=
  shellMeanSquare → macroscopicPeriodLaw → shellExcursion ∧ allDenominatorLaw ∧ allConvergentLaw

end RokickiConstant.Stammer
