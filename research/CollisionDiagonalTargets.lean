/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.WordCollision

/-! # Simultaneous exponential growth and diagonal tests for normality -/

open Real Filter

namespace RokickiConstant.GapWords

/-- Infinitely many samples force the same exponential lower bound at every
sufficiently long word length, without an upper cutoff on that length. -/
def simultaneousGrowth (d : ℕ → Bit) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ K₀ : ℕ, ∃ᶠ N : ℕ in atTop, ∀ K : ℕ, K₀ ≤ K →
    exp (c * K) ≤ collisionRatio d K N

/-- A single length chosen for each sample size tends to infinity and the
normalized collision probability grows subexponentially along it. -/
def collisionDiagonal (d : ℕ → Bit) (k : ℕ → ℕ) : Prop :=
  Tendsto k atTop atTop ∧ ∀ c : ℝ, 0 < c →
    ∀ᶠ N : ℕ in atTop, collisionRatio d (k N) N ≤ exp (c * k N)

/-- Test arbitrarily large fixed lengths, with the cutoff in N chosen last. -/
def sparseCollision (d : ℕ → Bit) : Prop :=
  ∀ c : ℝ, 0 < c → ∀ K₀ : ℕ, ∃ K : ℕ, K₀ ≤ K ∧
    ∀ᶠ N : ℕ in atTop, collisionRatio d K N ≤ exp (c * K)

end RokickiConstant.GapWords
