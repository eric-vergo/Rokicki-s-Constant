/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseCoprimeTargets

/-! # Intercepts with an odd half-period in base four -/

namespace RokickiConstant.CrossBase

/-- For either sign, if the rational intercept has base-four period dividing twice
an odd number after clearing a dyadic factor, its period divides two. -/
def oddHalfPeriodRestriction : Prop :=
  ∀ (d : ℕ → ℕ) (L t : ℕ) (r : ℚ), Odd L → (∀ j, d j ≤ 1) →
    (∀ N, ∃ n, ∀ j < N, d (n + j) = 0) → (∀ N, ∃ n, ∀ j < N, d (n + j) = 1) →
    (∃ A : ℤ, (2 : ℝ) ^ t * (4 ^ (2 * L) - 1) * r = A) →
    (3 * binaryTail d 0 + expansionTail 4 d 0 = r ∨
      3 * binaryTail d 0 - expansionTail 4 d 0 = r) →
    ∃ B : ℤ, (2 : ℝ) ^ t * 15 * r = B

end RokickiConstant.CrossBase
