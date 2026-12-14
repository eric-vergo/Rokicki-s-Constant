/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PrimeExcursionTargets

/-! # Scale checks for the power-width prime test -/

open Filter Real
namespace RokickiConstant.MarkedMoments

/-- Real variable ledger for the primitive error. -/
noncomputable def powerCost (C X H : ℝ) : ℝ :=
  2 * sqrt (2 * H) * ((2 * (C * primitiveScale (2 * X) (8 * H)) +
    2 * sqrt (2 * X) * log (2 * X) * (8 * H)^2) / log X)

/-- The entire error fits within half the guaranteed diagonal at sufficiently
large heights. The integer floor in the width is included. -/
def powerScaleLaw : Prop :=
  Tendsto powerWidth atTop atTop ∧
    ∀ C : ℝ, 0 ≤ C → ∀ᶠ X : ℕ in atTop,
      let H := powerWidth X
      2 ≤ H ∧ 4 * H^3 ≤ X ∧ 2 * H < X ∧ ((8 * H : ℕ) : ℝ) ≤ sqrt (2 * X) ∧
      (X : ℝ) ^ (1/3 : ℝ) ≤ 2 * H * log X ^ 13 ∧
      powerCost C X H ≤ (H : ℝ) * X / (16 * log X ^ 2)

end RokickiConstant.MarkedMoments
