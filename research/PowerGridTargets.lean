/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PowerOrderTargets

/-! # Uniform separation, including nonreduced and dyadic grids -/

open Filter Real
namespace RokickiConstant.Stammer

/-- The exact n-bit estimate includes every numerator, even if q divides it. -/
def powerGridLaw : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ q P : ℕ, 0 < q → 0 < P → 2^P ≡ 1 [MOD q] →
    256 * log (oddPrime n) ^ 8 * P < (oddPrime n : ℝ) ^ (1/6 : ℝ) →
    ∀ a : ℤ, 1 / (2 : ℝ)^n ≤ |q * (2 : ℝ)^n * rokickiConstant - a|

/-- The period may grow with n. The cutoff depends on δ but applies simultaneously
to all words on this exact half-open interval of indices. -/
def proportionalDigitLaw : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ P : ℕ, 0 < P →
    (∀ i : ℕ, i + P < ⌊δ*n⌋₊ → rokickiDigit (n+i+P) = rokickiDigit (n+i)) →
    (oddPrime n : ℝ) ^ (1/6 : ℝ) ≤ C * log (oddPrime n) ^ 8 * P

/-- Distance from every integer, for all moduli whose doubling order lies
below the stated threshold. No coprimality of a and q is assumed. -/
def proportionalGridLaw : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ q P : ℕ,
    0 < q → 0 < P → 2^P ≡ 1 [MOD q] →
    C * log (oddPrime n) ^ 8 * P < (oddPrime n : ℝ) ^ (1/6 : ℝ) →
    ∀ a : ℤ, 1 / (2 : ℝ)^⌊δ*n⌋₊ ≤ |q * (2 : ℝ)^n * rokickiConstant - a|

end RokickiConstant.Stammer
