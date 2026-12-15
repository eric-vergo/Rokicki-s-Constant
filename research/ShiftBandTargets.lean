/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.ShiftConvergentTargets

/-! # Three possible fractions between consecutive convergent denominators -/

namespace RokickiConstant.MixedPower

/-- The endpoints a/b and c/d bracket y strictly and have determinant ±1.
Even at threshold one there are at most three possible reduced hits with
denominator in [b,d). The last case selects the unique q ≡ d modulo b
in [b,2b), without any search over large partial quotients. -/
def shiftBandLaw : Prop :=
  ∀ (y : ℝ) (a b c d u q : ℤ), 0 < b → b ≤ q → q < d → IsCoprime u q →
    let σ := b*c - a*d
    σ^2 = 1 → 0 < σ * (b*y - a) → σ * (b*y - a) * d < 1 →
    (q:ℝ)^2 * |y - u/(q:ℝ)| ≤ 1 →
    (u = a ∧ q = b) ∨
      ∃ k : ℤ, 1 ≤ k ∧ u = c - k*a ∧ q = d - k*b ∧ (k = 1 ∨ q < 2*b)

end RokickiConstant.MixedPower
