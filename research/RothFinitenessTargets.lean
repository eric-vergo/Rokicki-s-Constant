/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.RidoutAtTwo

/-! # Ordinary Roth finiteness, including integer approximants -/

namespace RokickiConstant.ThirdGrid

/-- Unweighted approximation allows all reduced rationals, including zero. -/
def rothFiniteness : Prop :=
  ∀ x : ℝ, IsAlgebraic ℚ x → ∀ δ : ℝ, 0 < δ →
    {r : ℚ | |x - r| < 1 / (r.den : ℝ) ^ (2 + δ)}.Finite

/-- A single fixed gain over exponent two, for infinitely many distinct rationals. -/
def rothOccurrence (x : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ {r : ℚ | |x - r| < 1 / (r.den : ℝ) ^ (2 + δ)}.Infinite

end RokickiConstant.ThirdGrid
