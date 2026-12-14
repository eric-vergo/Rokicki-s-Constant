/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import RokickiConstant.General.Irrational
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # A symmetric approximation criterion over a fixed finite set of primes -/

open Filter Real Finset
namespace RokickiConstant.MixedPower

/-- Remove all prime factors in S. Only nonzero entries are used. -/
def outside (S : Finset ℕ) (x : ℤ) : ℕ :=
  ∏ p ∈ x.natAbs.primeFactors \ S, p ^ x.natAbs.factorization p

/-- A rational linear form evaluated at integer coordinates. -/
noncomputable def form (s : Finset ℕ) (b : ℕ → ℚ) (x : ℕ → ℤ) : ℝ :=
  ∑ j ∈ s, (b j : ℝ) * x j

/-- External input. One coordinate form at infinity is replaced by an algebraic
linear form with nonzero pivot. All finite places use coordinate forms. The
one-dimensional case says that no sufficiently large vector qualifies. -/
def oneFormSubspace : Prop :=
  ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → ∀ (s : Finset ℕ) (i : ℕ), i ∈ s →
    ∀ L : ℕ → ℝ, (∀ j ∈ s, IsAlgebraic ℚ (L j)) → L i ≠ 0 →
    ∀ η : ℝ, 0 < η → η < 1 → ∃ M₀ : ℝ, ∃ T : Set (ℕ → ℚ), T.Finite ∧
    (∀ b ∈ T, ∃ j ∈ s, b j ≠ 0) ∧
    ∀ x : ℕ → ℤ, (∀ j ∈ s, x j ≠ 0) →
      (∀ j ∈ s, |(x j : ℝ)| ≤ |(x i : ℝ)|) → M₀ ≤ |(x i : ℝ)| →
      |∑ j ∈ s, L j * x j| * (∏ j ∈ s, (outside S (x j) : ℝ)) ≤
        |(x i : ℝ)| ^ (1-η) → ∃ b ∈ T, form s b x = 0

/-- Fixed rational forms give numerator and denominator. Coordinates may be
shared. The number of terms, primes and saving exponent are fixed first. -/
def mixedApproximation (ξ : ℝ) : Prop :=
  ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime) ∧ ∃ (s : Finset ℕ) (A B : ℕ → ℚ)
    (ε : ℝ), 0 < ε ∧ ∃ᶠ D : ℕ in atTop, ∃ (x : ℕ → ℤ) (a : ℤ),
      (∀ j ∈ s, x j ≠ 0) ∧ form s A x = a ∧ form s B x = D ∧
      |ξ - a / (D:ℝ)| * (∏ j ∈ s, (outside S (x j) : ℝ)) ≤ 1 / (D:ℝ)^ε

/-- Neither the Subspace Theorem nor the occurrence hypothesis is assumed
to have been established for the Lean application. -/
def mixedPowerLaw : Prop :=
  oneFormSubspace → mixedApproximation rokickiConstant → Transcendental ℚ rokickiConstant

end RokickiConstant.MixedPower
