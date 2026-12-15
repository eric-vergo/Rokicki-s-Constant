/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseLayerTargets

/-! # Differences of sparse rotations for a factor of the denominator -/

namespace RokickiConstant.CrossBase

/-- The orbit of a nonzero signed difference avoids the open middle third. -/
def signedOrbit (q : ℕ) : Prop :=
  ∃ b : ℕ, 0 < b ∧ 3 * b ≤ q ∧
    ∀ j : ℕ, 3 * (4 ^ j * b % q) ≤ q ∨ 2 * q ≤ 3 * (4 ^ j * b % q)

/-- Every power of four fixing one factor of a reduced denominator either
fixes the whole denominator or forces a signed orbit on the other factor. -/
def factorOrbitRestriction : Prop :=
  ∀ (Q q R n t : ℕ) (A : ℤ), Odd Q → Q.Coprime A.natAbs → Q = q * R → R ∣ 4 ^ n - 1 →
    (3 * Real.rokickiConstant + (digitSeries (4 : ℂ)⁻¹).re = A / (2 ^ t * Q) ∨
      3 * Real.rokickiConstant - (digitSeries (4 : ℂ)⁻¹).re = A / (2 ^ t * Q)) →
    Q ∣ 4 ^ n - 1 ∨ signedOrbit q

end RokickiConstant.CrossBase
