/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PrimeExcursionTargets
import research.RootGridPrefixTargets
import Mathlib.NumberTheory.DiophantineApproximation.ContinuedFractions
import Mathlib.Data.Nat.Factorization.Induction

/-! # Power lower bounds on the odd part of every quadratic approximation -/

open Filter Finset Real
namespace RokickiConstant.Stammer
open MarkedMoments

/-- If the signed digits from index n through 2n−1 match a P-periodic sequence,
every segment of the contained height shell has bounded centered discrepancy. -/
def centeredPeriodLaw : Prop :=
  ∀ n P : ℕ, ∀ s : ℕ → ℝ, 0 < P → 2 * oddPrime n ≤ oddPrime (2*n) →
    (∀ i, |s i| ≤ 1) → (∀ i, s (i+P) = s i) →
    (∀ i < n, (ZMod.χ₄ (oddPrime (n+i)) : ℝ) = s i) →
    let m := (∑ i ∈ range P, s i) / (P : ℝ)
    |m| ≤ 1 ∧ ∀ H x : ℕ, |primeSegment (oddPrime n) (2 * oddPrime n) H x m| ≤ 4 * P

/-- The second-order prime count enters only to fit the dyadic shell into n digits. -/
def powerContainment : Prop := ∀ᶠ n : ℕ in atTop, 2 * oddPrime n ≤ oddPrime (2*n)

/-- A uniform multiplicative constant, with no restriction on the numerator's sign
or on the balance of the reduced rational's period. -/
def powerDenominatorLaw : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ D : ℕ in atTop, ∀ a : ℤ, D.Coprime a.natAbs →
    |rokickiConstant - (a : ℝ) / D| < 1 / (D : ℝ)^2 →
    log D ^ (1/6 : ℝ) ≤ C * log (log D) ^ 8 * (ordCompl[2] D : ℕ)

/-- Specialization to all ordinary convergents of sufficiently large denominator. -/
def powerConvergentLaw : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ D : ℕ in atTop, ∀ i : ℕ,
    (rokickiConstant.convergent i).den = D →
    log D ^ (1/6 : ℝ) ≤ C * log (log D) ^ 8 * (ordCompl[2] D : ℕ)

end RokickiConstant.Stammer
