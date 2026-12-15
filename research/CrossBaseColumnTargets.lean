/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseCoprimeTargets

/-! # The last collision of signed differences -/

namespace RokickiConstant.CrossBase

/-- At an integral triple of the binary difference, two zero difference
digits at odd separation force opposite signs at their successors
unless the initial readings coincide. -/
def lastColumnCollision : Prop :=
  ∀ (w u : ℕ → ℕ) (j L : ℕ), Odd L → (∀ i, w i ≤ 1) → (∀ i, u i ≤ 1) →
    binaryTail w 0 ∈ Set.Ioo 0 1 → binaryTail u 0 ∈ Set.Ioo 0 1 →
    (∃ a : ℤ, 3 * (binaryTail w 0 - binaryTail u 0) = a) →
    w j = u j → w (j + L) = u (j + L) →
    ((w (j + 1) ≤ u (j + 1) ∧ w (j + L + 1) ≤ u (j + L + 1)) ∨
     (u (j + 1) ≤ w (j + 1) ∧ u (j + L + 1) ≤ w (j + L + 1))) →
    binaryTail w 0 = binaryTail u 0

end RokickiConstant.CrossBase
