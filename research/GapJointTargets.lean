/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.GapCoordinateRecovery
import research.GapCodeSum

/-! # A rational sparse model with a non-dyadic change in the weighted sum -/

open Filter
namespace RokickiConstant.GapModel
open ErdosPrimeSeries

/-- Membership in the union of the dyadic grids. -/
def dyadic (y : ℝ) : Prop := ∃ (k : ℕ) (z : ℤ), 2^k * y = z

/-- One sequence witnesses every property, including actual changes arbitrarily late. -/
def jointSparseLaw : Prop :=
  ∀ (M K N : ℕ) (h : ℕ → ℕ), 0 < M → Tendsto h atTop atTop →
  ∃ (H x : ℕ → ℕ) (q : ℚ) (C : ℝ),
    H ≤ h ∧ Monotone H ∧ Tendsto H atTop atTop ∧
    (∀ᶠ n in atTop, H (2*n) ≤ 2*H n ∧ (H n : ℝ)^2 ≤ Real.log (n+2)) ∧
    model M (N+1) H x q ∧ x 0 = 2 ∧ primeSeries < q ∧ ¬dyadic (q - primeSeries) ∧
    (∀ n, x n ≡ primes n [MOD 4]) ∧ reading x = Real.rokickiConstant ∧
    (∀ j < K, coordinate x j = Real.primeBitCoordinate j) ∧
    (∀ j, dyadic (coordinate x j - Real.primeBitCoordinate j)) ∧
    (∃ᶠ n in atTop, x n ≠ primes n) ∧
    (∃ᶠ j in atTop, coordinate x j ≠ Real.primeBitCoordinate j) ∧
    (∀ D : ℕ, ∀ᶠ n in atTop, step x n ≤ D ∨ step primes n ≤ D → step x n = step primes n) ∧
    0 < C ∧ ∀ᶠ n in atTop, ((edits x primes n : ℝ) + edits (step x) (step primes) n) *
      Real.log (H n) ≤ C*n

end RokickiConstant.GapModel
