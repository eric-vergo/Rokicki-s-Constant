/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.UnbalancedDenominator

/-! # From a local excess of the prime digits to all convergent denominators -/

open Filter Real
namespace RokickiConstant.Stammer

/-- In every sufficiently late shell of n indices starting at n, some prefix has large
absolute excess of ones over zeros. -/
def shellExcursion : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∃ k ≤ n,
    exp (c * sqrt (log n)) < |excess n k|

/-- Quantitative odd-part escape for all reduced quadratic approximations,
including both balanced and unbalanced rational periods. -/
def allDenominatorLaw : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ D : ℕ in atTop, ∀ a : ℤ, D.Coprime a.natAbs →
    |rokickiConstant - (a : ℝ) / D| < 1 / (D : ℝ)^2 →
    exp (c * sqrt (log (log D))) ≤ (ordCompl[2] D : ℕ)

/-- The same inequality for every ordinary convergent of large enough denominator. -/
def allConvergentLaw : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ D : ℕ in atTop, ∀ i : ℕ,
    (rokickiConstant.convergent i).den = D →
    exp (c * sqrt (log (log D))) ≤ (ordCompl[2] D : ℕ)

end RokickiConstant.Stammer
