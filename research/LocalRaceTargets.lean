/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.RaceDenominatorTargets

/-! # One progression input for both balanced and unbalanced periods -/

open Filter Real

namespace RokickiConstant.Stammer

open MarkedMoments

/-- A finite obstruction from the class 3 modulo 4 alone. -/
def localPeriodLaw : Prop :=
  ∀ (a : ℤ) (n q P Y Z : ℕ) (V : ℝ),
    1 < q → q.Coprime 2 → q.Coprime a.natAbs →
    0 < P → P ≤ n → 2 ^ P ≡ 1 [MOD q] → gridExcess a q P ≠ 0 →
    |rokickiConstant - (a : ℝ) / ((2 : ℝ)^n * q)| < 1 / ((2 : ℝ)^n * q)^2 →
    oddPrime n ≤ Y → Y ≤ Z → Z ≤ oddPrime (2*n) → primeDiscrepancy Y Z 4 V →
    ((intervalPrimes Y Z).card : ℝ) ≤ P * (1 + 2 * (P : ℝ) + 2 * V)

/-- The same physical interval and progression bound handle both kinds of
period. No separate macroscopic-period estimate is assumed. -/
def localRaceLaw : Prop :=
  ∀ H R B Y Z V θ, raceLogInput H R B Y Z V θ → 0 < θ →
    (∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop, exp (η * sqrt (log n)) ≤ H n) →
    unbalancedGridEscape ∧ shellExcursion ∧ allDenominatorLaw ∧ allConvergentLaw

end RokickiConstant.Stammer
