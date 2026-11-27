/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseRelations

/-! # Excluding rational offsets using periodic blocks in the digits of the original constant -/

namespace RokickiConstant.CrossBase

/-- For either sign the proposed affine relation has a rational offset in the binary
grid with odd denominator dividing `2 ^ T - 1`. Absorbing a binary power into `u` and `v`
allows the grid to have arbitrary power-of-two denominator as well. -/
def periodicOffsetObstructionAt (k T : ℕ) : Prop :=
  let D := 2 ^ T - 1
  ∀ m u v : ℕ, 0 < m → ((2 ^ k) ^ T - 1) / D ∣ m → ∀ A : ℤ,
    ¬relation k v (D * m) A ((D : ℤ) * 2 ^ u) ∧
    ¬relation k v (D * m) A (-((D : ℤ) * 2 ^ u))

/-- Odd periods are excluded by digit density on proportional index intervals. -/
def oddPeriodOffsetObstruction : Prop :=
  ∀ k T : ℕ, 2 ≤ k → Odd T → periodicOffsetObstructionAt k T

/-- All periods are excluded if every sufficiently large proportional index interval
contains the required fixed zero runs. -/
def allPeriodOffsetObstruction : Prop :=
  ∀ k T : ℕ, 2 ≤ k → 0 < T → periodicOffsetObstructionAt k T

end RokickiConstant.CrossBase
