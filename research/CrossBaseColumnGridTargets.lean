/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseCoprimeTargets

/-! # An odd order factor and one negating scale -/

namespace RokickiConstant.CrossBase

/-- A single negating power admits an arbitrary factor of odd order
if the latter order divides the negating exponent. -/
def columnRestriction : Prop :=
  ∀ (d : ℕ → ℕ) (a L t : ℕ) (r : ℚ), Odd L →
    (∀ j, d j ≤ 1) →
    (∀ K, ∃ n, ∀ j < K, d (n + j) = 0) → (∀ K, ∃ n, ∀ j < K, d (n + j) = 1) →
    (∃ A : ℤ, (2 : ℝ) ^ t * ((4 ^ (2 ^ a * L) + 1) * (4 ^ L - 1)) * r = A) →
    (3 * binaryTail d 0 + expansionTail 4 d 0 = r ∨
      3 * binaryTail d 0 - expansionTail 4 d 0 = r) →
    ∃ B : ℤ, (2 : ℝ) ^ t * 15 * r = B

end RokickiConstant.CrossBase
