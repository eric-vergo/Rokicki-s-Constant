/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.RaceLowerBoundTargets
import Mathlib.NumberTheory.Divisors

/-! # Positive even shifts and triangular main terms -/

open Finset

namespace RokickiConstant.MarkedMoments

/-- Group each odd index with its double. -/
noncomputable def foldedWeight (w : ℕ → ℝ) (k : ℕ) : ℝ :=
  w (2 * k + 1) + w (2 * (2 * k + 1))

/-- Positive even shifts of a divisor sum with the real quarter-turn weight. -/
noncomputable def triangularDivisor (w : ℕ → ℝ) (H : ℕ) : ℝ :=
  ∑ j ∈ range H, ((H - 2 * (j + 1) : ℕ) : ℝ) * (-1 : ℝ) ^ (j + 1) *
    ∑ d ∈ (2 * (j + 1)).divisors, w d

/-- Divisor coefficients supported off multiples of four suffice.
The diagonal D is kept separate from the positive shifts. -/
def twistedDivisorLaw : Prop :=
  ∀ (w : ℕ → ℝ), (∀ d, 4 ∣ d → w d = 0) → ∀ H D,
    D + 2 * triangularDivisor w H / H = twistedModel H D (foldedWeight w) ∧
    |triangularDivisor w H| ≤ H * ∑ k ∈ range H, |foldedWeight w k|

end RokickiConstant.MarkedMoments
