/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseIrrationality

/-! # Coprime binary coefficient and a prescribed rational intercept grid -/

namespace RokickiConstant.CrossBase

/-- A nonzero binary coefficient which is invertible on the compressed grid excludes
both unit sparse slopes. Any power of two in the intercept denominator is allowed. -/
def coprimeGridObstruction : Prop :=
  ∀ (d : ℕ → ℕ) (k L q t : ℕ) (r : ℚ), 2 ≤ k → 0 < L → 0 < q → q.Coprime (2 ^ L - 1) →
  (∀ j, d j ≤ 1) → (∀ N, ∃ n, ∀ j < N, d (n + j) = 0) →
  (∀ N, ∃ n, ∀ j < N, d (n + j) = 1) →
  (∃ A : ℤ, (2 : ℝ) ^ t * ((2 : ℝ) ^ (k * L) - 1) * r = A) →
  (q : ℝ) * binaryTail d 0 + expansionTail (2 ^ k) d 0 ≠ r ∧
    (q : ℝ) * binaryTail d 0 - expansionTail (2 ^ k) d 0 ≠ r

end RokickiConstant.CrossBase
