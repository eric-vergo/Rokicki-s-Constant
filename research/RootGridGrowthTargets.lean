/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.RootGridPrefixTargets
import research.RootDiscrepancyTargets

/-! # Growing odd parts of reduced quadratic approximations -/

open Filter Real Finset

namespace RokickiConstant.Stammer

/-- Signed digit excess over a full turn of the rational tail. It depends on the
numerator as well as the odd denominator. -/
noncomputable def gridExcess (a : ℤ) (q P : ℕ) : ℝ :=
  2 * ∑ i ∈ range P, (rootGridDigit a q i : ℝ) - P

/-- Let L be the integer binary logarithm of the denominator. An unbalanced rational
period forces a square-root lower bound on the odd part, up to log(L)^(3/2). -/
def rootOddPartBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℕ in atTop, ∀ (a : ℤ) (n q P : ℕ),
    1 < q → q.Coprime 2 → q.Coprime a.natAbs → Nat.log 2 (2^n*q) = L →
    0 < P → P ≤ q → 2^P ≡ 1 [MOD q] → gridExcess a q P ≠ 0 →
    |rokickiConstant - (a:ℝ)/((2:ℝ)^n*q)| < 1/((2:ℝ)^n*q)^2 →
    sqrt L ≤ C * q * (sqrt (log L) * log L)

end RokickiConstant.Stammer
