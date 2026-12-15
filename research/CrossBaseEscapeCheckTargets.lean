/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseEscapeOrbitTargets

/-! # Realizing all branch choices and locating large discrepancy -/

open Finset

namespace RokickiConstant.CrossBase.Escape

/-- Every sequence of branch choices can be realized by a chain of real lifts. -/
def allBranchChains : Prop :=
  ∀ (c : ℕ) (a : ℕ → ℕ) (s : ℕ → ℤ) (k : ℕ → Fin 3),
    c ≤ 1 → (∀ j, a j ≤ 1) → (∀ j, s j = 1 ∨ s j = -1) →
    ∃ W : ℕ → ℕ → ℕ, (∀ j i, W j i ≤ 1) ∧ (∀ i, W 0 i = c) ∧
      ∀ j, Lift (W j) (W (j + 1)) ∧
        3 * binaryTail (W (j + 1)) 0 =
          Int.fract (s j * (expansionTail 4 (W j) 0 - expansionTail 4 (phase (a j)) 0)) +
            ((k j : ℕ) : ℝ)

/-- In every such orbit, some prefix through two periods has absolute digit
excess at least half the length of the guaranteed constant run. -/
def orbitPrefixDiscrepancy : Prop :=
  ∀ W : ℕ → ℕ → ℕ, (∀ j i, W j i ≤ 1) → (∃ c, ∀ i, W 0 i = c) →
    (∀ j, Lift (W j) (W (j + 1))) →
    ∀ j : ℕ, ∃ n ≤ 4 * 6 ^ j,
      (2 : ℤ) ^ j ≤ 2 * |2 * (∑ i ∈ range n, (W j i : ℤ)) - n|

end RokickiConstant.CrossBase.Escape
