/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import RokickiConstant.General.GeneratingSeries

/-! # Finite denominator tests for the two original prime readings -/

namespace RokickiConstant.CrossBase

/-- Denominators at three scales from the certified 12,288-digit prime prefix.
No coprimality, parity or recurrence hypothesis is required. -/
def fareyRestriction : Prop :=
  ∀ (Q t : ℕ) (A : ℤ), 0 < Q →
    (3 * Real.rokickiConstant + (digitSeries (4 : ℂ)⁻¹).re = A / (2 ^ t * Q) ∨
      3 * Real.rokickiConstant - (digitSeries (4 : ℂ)⁻¹).re = A / (2 ^ t * Q)) →
    2 ^ 6140 < 2 ^ t * Q ∧ (t ≤ 12032 → 2 ^ 120 < Q) ∧ (Q = 15 → 12280 < t)

end RokickiConstant.CrossBase
