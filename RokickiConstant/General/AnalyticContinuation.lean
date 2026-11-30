/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude Opus 5.5
-/
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Complex.Basic

/-! # Analytic continuation from the open unit disk -/

open Filter Topology
namespace RokickiConstant

/-- `F` continues analytically across `ζ`: some function analytic at `ζ` agrees with `F` on the
points of a neighbourhood of `ζ` that lie in the open unit disk. Only values of `F` inside the
disk are used, so the totalized value of a divergent `tsum` outside the disk plays no role. -/
def HasAnalyticContinuationAt (F : ℂ → ℂ) (ζ : ℂ) : Prop :=
  ∃ g : ℂ → ℂ, AnalyticAt ℂ g ζ ∧ ∀ᶠ z in 𝓝 ζ, ‖z‖ < 1 → g z = F z

/-- The unit circle is the natural boundary of `F`: `F` continues analytically across no point of
the circle. -/
def HasNaturalBoundary (F : ℂ → ℂ) : Prop :=
  ∀ ζ : ℂ, ‖ζ‖ = 1 → ¬ HasAnalyticContinuationAt F ζ

end RokickiConstant
