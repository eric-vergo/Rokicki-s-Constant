/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PrimeExcursionTargets

/-! # Fixed-class prime counts needed for the power-width projection -/

open Filter Real
namespace RokickiConstant.MarkedMoments

/-- The density bounds hold at every sufficiently large integer height and
for all real centers in the full drift interval. -/
def powerDensityLaw : Prop :=
  ∀ᶠ X : ℕ in atTop, 1 / (4 * log X) ≤ primeMass X ∧
    ∀ m : ℝ, |m| ≤ 1 → (X : ℝ) / (2 * log X) ≤ centeredCount X (2 * X) m

end RokickiConstant.MarkedMoments
