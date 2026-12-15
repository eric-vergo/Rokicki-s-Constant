/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseOrbitTargets

/-! # Reduced denominators after signed rotation exclusions -/

namespace RokickiConstant.CrossBase

/-- The signed difference sieve raises the three-layer lower bound
at the actual prime readings. -/
def orbitBound : Prop :=
  ∀ (Q t : ℕ) (A : ℤ), Odd Q → Q.Coprime A.natAbs →
    (3 * Real.rokickiConstant + (digitSeries (4 : ℂ)⁻¹).re = A / (2 ^ t * Q) ∨
      3 * Real.rokickiConstant - (digitSeries (4 : ℂ)⁻¹).re = A / (2 ^ t * Q)) →
    Q = 15 ∨ (threeLayers Q ∧ 9615 ≤ Q)

end RokickiConstant.CrossBase
