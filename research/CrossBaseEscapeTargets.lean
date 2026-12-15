/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import Mathlib

/-! # Carry counts for the three escaping branches at denominator fifteen -/

open Finset

namespace RokickiConstant.CrossBase.Escape

/-- For a binary stream `w` at alternating phase `e`, `δ i = ±(w i - e i)` and
`B i` records a negative sparse difference at shift `i`. The two digits of
the fractional difference are `B i` and `δ i + 2 * B i - B (i + 1)`. -/
structure Input (P : ℕ) (δ B : ℕ → ℤ) : Prop where
  delta_period : Function.Periodic δ P
  borrow_period : Function.Periodic B P
  escape : ¬ 3 ∣ ∑ i ∈ range P, δ i

/-- The division of a binary expansion by three. The two integer parts of three
times the successive binary tails are `K` and `L`. -/
structure Division (δ B K L u : ℕ → ℤ) : Prop where
  even_bound : ∀ i, K i ∈ Set.Icc 0 2
  odd_bound : ∀ i, L i ∈ Set.Icc 0 2
  even_step : ∀ i, 2 * K i + B i = 3 * u (2 * i) + L i
  odd_step : ∀ i, 2 * L i + (δ i + 2 * B i - B (i + 1)) = 3 * u (2 * i + 1) + K (i + 1)

/-- Three equally spaced rotations average the output imbalance and give half
of the new borrows. Here phase zero starts with 0 and phase one with 1. -/
def escapeCounts : Prop :=
  ∀ (P : ℕ) (δ B K L u : ℕ → ℤ), Input P δ B → Division δ B K L u →
    Function.Periodic u (6 * P) ∧
    (∑ i ∈ range (6 * P), u i) - 3 * (P : ℤ) =
      (∑ i ∈ range P, δ i) + 2 * (∑ i ∈ range P, B i) - P ∧
    ∀ e : ℤ, (e = 0 ∨ e = 1) →
      (∑ i ∈ range (3 * P), ((if K i < 1 + e then 1 else 0) +
        (if L i < 2 - e then 1 else 0) : ℤ)) = 3 * P

end RokickiConstant.CrossBase.Escape
