/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseCoprimeTargets

/-! # Synchronization of constant and alternating runs at denominator fifteen -/

namespace RokickiConstant.CrossBase

/-- A block of length at least three with period dividing two, whose
period-two relation fails immediately to the left. -/
def runTwo (d : ℕ → ℕ) (n l : ℕ) : Prop :=
  0 < n ∧ 3 ≤ l ∧ d (n - 1) ≠ d (n + 1) ∧
    ∀ j, j + 2 < l → d (n + j) = d (n + j + 2)

/-- Uniform alignment of all sufficiently late constant and alternating
runs, at every power of two. -/
def fifteenthsSync : Prop :=
  ∀ (d : ℕ → ℕ) (s A : ℤ) (t : ℕ), (∀ i, d i ≤ 1) → (s = 1 ∨ s = -1) →
    3 * binaryTail d 0 = A / (2 ^ t * 15) + s * expansionTail 4 d 0 →
    ((15 : ℤ) ∣ A + s * 2 ^ t ∨ (15 : ℤ) ∣ A + s * 2 ^ t * 4) →
    ∀ (k n l : ℕ), runTwo d n l → 3 * 2 ^ k ≤ l + 3 → (t + 2) * 2 ^ k ≤ n → 2 ^ k ∣ n

end RokickiConstant.CrossBase
