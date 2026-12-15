/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapPhaseCollisionTargets
import Mathlib.Data.Nat.Log

/-! # One explicit moving period for the conditional collision criterion -/

open Filter Real
namespace RokickiConstant.GapCarry
open ErdosPrimeSeries

/-- Factorial of the twice iterated binary integer logarithm. -/
def collisionPeriod (N : ℕ) := (Nat.log 2 (Nat.log 2 N)).factorial

/-- A finer phase partition can only increase the collision probability. -/
def collisionRefinement : Prop :=
  ∀ N s t : ℕ, 0 < s → 0 < t → s ∣ t → phaseCollision N s ≤ phaseCollision N t

/-- Every fixed positive period divides the explicit period eventually.
The period itself is eventually at most the cube root of the sample size. -/
def collisionPeriodLaw : Prop :=
  (∀ N, 0 < collisionPeriod N) ∧ (∀ᶠ N in atTop, collisionPeriod N ^ 3 ≤ N) ∧
    (∀ t : ℕ, 0 < t → ∀ᶠ N in atTop, t ∣ collisionPeriod N)

/-- The single statistic can be tested without specifying a putative denominator. -/
def movingCollisionCriterion : Prop :=
  (∀ ε : ℝ, 0 < ε → ∃ᶠ N : ℕ in atTop,
    log N * phaseCollision N (collisionPeriod N) ≤ 8/9 + ε) → Irrational primeSeries

end RokickiConstant.GapCarry
