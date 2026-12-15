/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseRationalPhase

/-! # The periodic words produced by the surviving fifteenths phases -/

open Finset

namespace RokickiConstant.CrossBase.Escape

/-- The two alternating words represent the two surviving positive sparse phases. -/
def phase (a i : ℕ) : ℕ := (a + i) % 2

/-- One of the three lifts of a signed sparse difference to binary. -/
def Lift (w u : ℕ → ℕ) : Prop :=
  ∃ (a : ℕ) (s : ℤ), a ≤ 1 ∧ (s = 1 ∨ s = -1) ∧
    IntCongr (3 * binaryTail u 0)
      (s * (expansionTail 4 w 0 - expansionTail 4 (phase a) 0))

/-- Every chain of real lifts from a constant binary word has imbalance of absolute
value one on each indicated period, and contains long constant and alternating blocks.
Both the sign and alternating phase may change at every step. -/
def periodicEscapeOrbit : Prop :=
  ∀ W : ℕ → ℕ → ℕ, (∀ j i, W j i ≤ 1) → (∃ c, ∀ i, W 0 i = c) →
    (∀ j, Lift (W j) (W (j + 1))) →
    ∀ j : ℕ, Function.Periodic (W j) (2 * 6 ^ j) ∧
      |(∑ i ∈ range (2 * 6 ^ j), (W j i : ℤ)) - 6 ^ j| = 1 ∧
      (∃ n, ∀ i < 2 ^ j, W j (n + i) = W j n) ∧
      (0 < j → ∀ a ≤ 1, ∃ n, ∀ i < 2 ^ j, W j (2 * n + i) = phase a i)

end RokickiConstant.CrossBase.Escape
