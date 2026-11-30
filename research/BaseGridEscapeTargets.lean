/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.DyadicPrimeDeficitTargets
import RokickiConstant.General.Irrational

/-! # Denominator escape for the prime digits in arbitrary integer bases -/

open Filter Real Topology

namespace RokickiConstant.Stammer

/-- Quadratic-scale exclusion on every fixed multiple of a base-power grid. -/
def baseGridQuadraticLaw (b : ℕ) : Prop :=
  ∀ q : ℕ, 0 < q → ∀ K : ℝ, 0 < K → ∀ᶠ n : ℕ in atTop, ∀ a : ℤ,
    K / ((q:ℝ)*(b:ℝ)^n)^2 < |rokickiConstantBase b - a/((q:ℝ)*(b:ℝ)^n)|

/-- Along ordinary convergents in base p^h the prime-to-p factor tends to infinity. -/
def primePowerConvergentEscape (p h : ℕ) : Prop :=
  Tendsto (fun i ↦ ordCompl[p] ((rokickiConstantBase (p^h)).convergent i).den) atTop atTop

end RokickiConstant.Stammer
