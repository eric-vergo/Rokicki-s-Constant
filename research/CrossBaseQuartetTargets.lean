/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseCoprimeTargets

/-! # Two distinct negation scales -/

namespace RokickiConstant.CrossBase

/-- Two powers of four acting by negation on separate denominator factors
force the fifteenths grid when the larger exponent is an even multiple
of the smaller one. -/
def quartetRestriction : Prop :=
  ∀ (d : ℕ → ℕ) (N M t : ℕ) (r : ℚ), 0 < N → 0 < M → 2 * M ∣ N →
    (∀ j, d j ≤ 1) →
    (∀ K, ∃ n, ∀ j < K, d (n + j) = 0) → (∀ K, ∃ n, ∀ j < K, d (n + j) = 1) →
    (∃ A : ℤ, (2 : ℝ) ^ t * ((4 ^ N + 1) * (4 ^ M + 1)) * r = A) →
    (3 * binaryTail d 0 + expansionTail 4 d 0 = r ∨
      3 * binaryTail d 0 - expansionTail 4 d 0 = r) →
    ∃ B : ℤ, (2 : ℝ) ^ t * 15 * r = B

end RokickiConstant.CrossBase
