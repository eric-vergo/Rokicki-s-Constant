/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import RokickiConstant.General.GeneratingSeries
import Mathlib.FieldTheory.Finite.Basic

/-! # Denominators meeting three distinct factors of a period grid -/

namespace RokickiConstant.CrossBase

/-- Successive factors in the binary splitting of a period of four. -/
def layer (L : ℕ) : ℕ → ℕ
  | 0 => 4 ^ L - 1
  | i + 1 => 4 ^ (2 ^ i * L) + 1

/-- Three distinct primes in increasing period layers, with the third
beyond the first eightfold grid. -/
def threeLayers (Q : ℕ) : Prop :=
  ∃ L i j k p q r : ℕ, Odd L ∧ i < j ∧ j < k ∧ 4 ≤ k ∧
    p.Prime ∧ q.Prime ∧ r.Prime ∧ p ≠ q ∧ q ≠ r ∧ p ≠ r ∧
    p ∣ Q ∧ q ∣ Q ∧ r ∣ Q ∧
    p ∣ layer L i ∧ q ∣ layer L j ∧ r ∣ layer L k

/-- The unconditional arithmetic alternative for either sign on
the original prime stream. Common odd factors need not be cancelled. -/
def layerRestriction : Prop :=
  ∀ (Q t : ℕ) (A : ℤ), Odd Q →
    (3 * Real.rokickiConstant + (digitSeries (4 : ℂ)⁻¹).re = A / (2 ^ t * Q) ∨
      3 * Real.rokickiConstant - (digitSeries (4 : ℂ)⁻¹).re = A / (2 ^ t * Q)) →
    ((Q : ℤ) ∣ 15 * A ∨ threeLayers Q)

/-- For a reduced odd denominator the only possible exception below
the three-prime threshold is fifteen. -/
def reducedLayerRestriction : Prop :=
  ∀ (Q t : ℕ) (A : ℤ), Odd Q → Q.Coprime A.natAbs →
    (3 * Real.rokickiConstant + (digitSeries (4 : ℂ)⁻¹).re = A / (2 ^ t * Q) ∨
      3 * Real.rokickiConstant - (digitSeries (4 : ℂ)⁻¹).re = A / (2 ^ t * Q)) →
    (Q = 15 ∨ (threeLayers Q ∧ 2895 ≤ Q))

end RokickiConstant.CrossBase
