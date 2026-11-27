/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseRelations

/-! # Run growth in relations between two evaluations of the prime-digit series -/

namespace RokickiConstant.CrossBase

/-- No positive power of two can be the coefficient of the binary value when the sparse
value has positive coefficient. -/
def positiveDyadicObstruction : Prop :=
  ∀ k v m u : ℕ, 2 ≤ k → 0 < m → ∀ A : ℤ, ¬relation k v m A ((2 : ℤ) ^ u)

/-- A negative power-of-two coefficient is impossible when the sparse coefficient makes
the all-ones base-`2 ^ k` tail integral. -/
def negativeDyadicObstruction : Prop :=
  ∀ k v m u : ℕ, 2 ≤ k → 0 < m → 2 ^ k - 1 ∣ m → ∀ A : ℤ,
    ¬relation k v m A (-((2 : ℤ) ^ u))

end RokickiConstant.CrossBase
