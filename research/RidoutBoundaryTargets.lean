/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.RidoutAtTwo
import research.MixedPowerTargets

/-! # The denominator-one boundary and the one-place specialization -/

namespace RokickiConstant.ThirdGrid

/-- At x = 1 infinitely many reduced integers pass the numerator-side test at any exponent. -/
def integerExceptions : Prop :=
  ∀ δ : ℝ, 0 < δ → {r : ℚ | r.den = 1 ∧ valuationEntry true r ≠ 0 ∧
    |(1 : ℝ) - r| / (2 : ℝ) ^ (valuationEntry true r).factorization 2 <
      1 / (r.den : ℝ) ^ (2 + δ)}.Infinite

/-- For denominator greater than one the finite exceptional sets follow
from a single algebraic linear form with the coordinate forms at two. -/
def ridoutOfSubspace : Prop := MixedPower.oneFormSubspace → RidoutAtTwo

end RokickiConstant.ThirdGrid
