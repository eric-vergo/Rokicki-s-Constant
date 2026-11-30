/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import RokickiConstant.General.GridApproximation

/-! # Denominator-grid separation with quantitative losses -/

open Filter Real

namespace RokickiConstant.Stammer

/-- Fourth-root-scale lower endpoint for the Nth root of the nearest grid error. -/
def quarterGridLaw : Prop :=
  ∀ q : ℕ, 0 < q → 1/4 ≤ liminf (fun n : ℕ ↦
    |rokickiConstant - round (q*2^n*rokickiConstant) / (q*2^n)| ^ ((n:ℝ)⁻¹)) atTop

/-- An eventual simultaneous bound for every numerator at each sufficiently late grid. -/
def gridPowerLoss (q : ℕ) (β : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ a : ℤ, (1/2 : ℝ)^((n : ℝ)+(n : ℝ)^β) ≤
    |rokickiConstant - a / ((q : ℝ)*2^n)|

end RokickiConstant.Stammer
