/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseMeasurementGapTargets
import RokickiConstant.General.ErrorDistribution

/-! # Normality tested by folded prediction errors -/

open Real Filter Topology Finset

namespace RokickiConstant.CrossBase

/-- Uniform distribution on the real unit interval, tested at every interior threshold.
The strict comparisons include every index in the denominator, even for real readings
outside the interval. Interior thresholds determine the entire continuous distribution. -/
def UnitUniform (u : ℕ → ℝ) : Prop := ∀ t : ℝ, 0 < t → t < 1 →
  Tendsto (fun N : ℕ ↦ (((range N).filter fun n ↦ u n < t).card : ℝ) / N) atTop (𝓝 t)

/-- Folding a binary tail about one half and rescaling to the whole unit interval. -/
noncomputable def foldedTail (d : ℕ → ℕ) (n : ℕ) : ℝ :=
  2 * min (binaryTail d n) (1 - binaryTail d n)

/-- The equivalence includes streams with terminating or eventually-one binary expansions. -/
def foldedTailNormalityLaw : Prop := ∀ d : ℕ → ℕ, (∀ j, d j ≤ 1) →
  (UnitUniform (foldedTail d) ↔ IsNormalSeq 2 d)

/-- The actual seeded gap gives an observable equivalent to normality of the original number. -/
def measurementNormalityLaw : Prop := ∀ b : ℕ, 3 ≤ b → ∃ S : ℕ,
  (UnitUniform (fun N ↦ ((b:ℝ)-2)/(b-1) * 2^N * measurementGap b S N) ↔
    Real.IsNormal rokickiConstant 2)

end RokickiConstant.CrossBase
