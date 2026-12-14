/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.external.EvenSquareTargets

/-! # The range of the class-three probabilities across eligible populations -/

open Finset
namespace RokickiConstant.EvenSquares

/-- Number of omitted odd-prime tests for the given radix. -/
noncomputable def deletions (b : ℕ) : ℕ := by
  classical
  exact ((range (b + 1)).filter fun q ↦ q.Prime ∧ q ≠ 2 ∧ ¬ fresh b q).card

/-- The least odd prime outside the radix. -/
noncomputable def firstOutside (b : ℕ) : ℕ :=
  Nat.nth (fun q ↦ q.Prime ∧ q ≠ 2 ∧ ¬ q ∣ b) 0

/-- For every even radix the correction to an integral power of two times the original
constant is rational, and its sign relative to one half has a finite test. -/
def biasLaw (b : ℕ) : Prop :=
  (∃ r : ℚ, classMass b = 2 ^ deletions b * Real.rokickiConstant + r) ∧
  Irrational (classMass b) ∧
  (classMass b < 1 / 2 ↔ 12 ∣ b ∧ firstOutside b % 4 = 1) ∧
  (1 / 2 < classMass b ↔ ¬ 12 ∣ b ∨ firstOutside b % 4 = 3)

/-- As b varies the separate population probabilities meet every open subinterval.
Equal probabilities require the same deletion count and matching digits through
a common cutoff beyond both radices. -/
def globalLaw : Prop :=
  (∀ b : ℕ, 2 ≤ b → Even b → biasLaw b) ∧
  (∀ x y : ℝ, 0 ≤ x → x < y → y ≤ 1 →
    ∃ b : ℕ, 4 ∣ b ∧ 2 ≤ b ∧ x < classMass b ∧ classMass b < y) ∧
  (∀ b c : ℕ, 2 ≤ b → Even b → 2 ≤ c → Even c →
    (classMass b = classMass c ↔ deletions b = deletions c ∧
      ∀ j < max b c, Nat.nth (fresh b) j % 4 = Nat.nth (fresh c) j % 4))

end RokickiConstant.EvenSquares
