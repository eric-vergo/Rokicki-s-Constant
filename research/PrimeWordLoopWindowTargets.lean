/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Window bound for periods of opposite sign -/

open Finset
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Words.Loops

/-- A common prefix leaving at most `s` starts with incomplete overlap
forces a bound on both periods together. -/
def windowLaw : Prop :=
  ∀ (f g : ℕ → ℤ) (P Q s : ℕ), Function.Periodic f P → Function.Periodic g Q →
    0 < ∑ i ∈ range P, f i → (∑ i ∈ range Q, g i) < 0 →
    (∀ i, f i ≤ 1) → (∀ i, -1 ≤ g i) →
    (∀ i, i + s + 1 < P + Q → f i = g i) → P + Q ≤ 2*s^2

/-- Share the uncovered diagonals between opposite corners. -/
def sharpWindowLaw : Prop :=
  ∀ (f g : ℕ → ℤ) (P Q s : ℕ), Function.Periodic f P → Function.Periodic g Q →
    0 < ∑ i ∈ range P, f i → (∑ i ∈ range Q, g i) < 0 →
    (∀ i, f i ≤ 1) → (∀ i, -1 ≤ g i) →
    (∀ i, i + s + 1 < P + Q → f i = g i) → 2*(P+Q) ≤ (s+1)^2

end RokickiConstant.MarkedMoments.Lag.Words.Loops
