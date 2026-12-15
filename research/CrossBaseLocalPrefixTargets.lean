/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import RokickiConstant.General.GeneratingSeries

/-! # Dyadic exponents at every odd denominator -/

namespace RokickiConstant.CrossBase

/-- The last digits of the certified prefix test both signed
intercepts uniformly over all odd factors. -/
def localPrefixRestriction : Prop :=
  ∀ (Q t : ℕ) (A : ℤ), Odd Q →
    (3 * Real.rokickiConstant + (digitSeries (4 : ℂ)⁻¹).re = A / (2 ^ t * Q) → 12282 < t) ∧
    (3 * Real.rokickiConstant - (digitSeries (4 : ℂ)⁻¹).re = A / (2 ^ t * Q) → 12284 < t)

end RokickiConstant.CrossBase
