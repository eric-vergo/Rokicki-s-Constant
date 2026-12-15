/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseCoprimeTargets

/-! # Denominators from powers of four congruent to minus one -/

namespace RokickiConstant.CrossBase

/-- A power of four acting as negation away from a factor three forces
the fifteenths grid, with no bound on the order of four. -/
def oppositeRestriction : Prop :=
  ∀ (d : ℕ → ℕ) (N t : ℕ) (r : ℚ), 0 < N → (∀ j, d j ≤ 1) →
    (∀ M, ∃ n, ∀ j < M, d (n + j) = 0) → (∀ M, ∃ n, ∀ j < M, d (n + j) = 1) →
    (∃ A : ℤ, (2 : ℝ) ^ t * (3 * (4 ^ N + 1)) * r = A) →
    (3 * binaryTail d 0 + expansionTail 4 d 0 = r ∨
      3 * binaryTail d 0 - expansionTail 4 d 0 = r) →
    ∃ B : ℤ, (2 : ℝ) ^ t * 15 * r = B

end RokickiConstant.CrossBase
