/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.RaceLogTargets
import research.RaceShellExcursionTargets

/-! # Large shell discrepancies from ordinary progression bounds -/

open Filter Real

namespace RokickiConstant.Stammer

open MarkedMoments

/-- Only one width is needed for each shell. -/
def exponentialRace : Prop :=
  ∃ (H : ℕ → ℕ) (θ η : ℝ), 0 < θ ∧ 0 < η ∧
    ∀ᶠ n : ℕ in atTop, exp (η * sqrt (log n)) ≤ H n ∧ H n ≤ oddPrime (2*n) ∧
      θ < shellEnergy n (H n) / (H n * (n : ℝ))

/-- Transfer from the logarithmic projection estimate to denominator growth. -/
def raceDenominatorLaw : Prop :=
  (exponentialRace → shellMeanSquare) ∧
  ∀ H R B Y Z V θ, raceLogInput H R B Y Z V θ → 0 < θ →
    (∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop, exp (η * sqrt (log n)) ≤ H n) →
    shellMeanSquare ∧ shellExcursion ∧
      (macroscopicPeriodLaw → allDenominatorLaw ∧ allConvergentLaw)

end RokickiConstant.Stammer
