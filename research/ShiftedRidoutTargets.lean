/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.RidoutConvergents

/-! # A fixed translated numerator in the two-adic convergent test -/

open Filter Real Topology

namespace RokickiConstant.ThirdGrid

/-- A convergent of the original number is tested against one fixed integer direction.
The numerator includes its sign before the two-adic valuation is taken. -/
def FrequentShiftedNumerator (x : ℝ) (s : ℤ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ n : ℕ in atTop,
    let r := x.convergent n
    let m := (r.num + s * r.den).natAbs
    1 < r.den ∧ m ≠ 0 ∧ (r.den : ℝ) ^ ε ≤ (2 : ℝ) ^ m.factorization 2

/-- Integer translation preserves the real approximation error and the reduced denominator,
so the same one-place Ridout input applies in every fixed integer direction. -/
def shiftedRidoutLaw : Prop := ∀ (x : ℝ) (s : ℤ), Irrational x → RidoutAtTwo →
  FrequentShiftedNumerator x s → Transcendental ℚ x

end RokickiConstant.ThirdGrid
