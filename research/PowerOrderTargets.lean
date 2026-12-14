/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PowerDenominatorTargets

/-! # Excluding short periods of actual digit shells and rational repetends -/

open Filter Real
namespace RokickiConstant.Stammer

/-- A period need only give equality where both positions lie in the n-digit shell. -/
def powerDigitLaw : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ P : ℕ, 0 < P →
    (∀ i : ℕ, i + P < n → rokickiDigit (n+i+P) = rokickiDigit (n+i)) →
    (oddPrime n : ℝ) ^ (1/6 : ℝ) ≤ 256 * log (oddPrime n) ^ 8 * P

/-- All sufficiently large quadratic approximants are nondyadic. Every positive
doubling period is large, in particular the multiplicative order itself. -/
def powerOrderLaw : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ D : ℕ in atTop, ∀ a : ℤ, D.Coprime a.natAbs →
    |rokickiConstant - (a : ℝ) / D| < 1 / (D : ℝ)^2 →
    let q := ordCompl[2] D
    1 < q ∧ ∀ P : ℕ, 0 < P → 2^P ≡ 1 [MOD q] →
      log D ^ (1/6 : ℝ) ≤ C * log (log D) ^ 8 * P

end RokickiConstant.Stammer
