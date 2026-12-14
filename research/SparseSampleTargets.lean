/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.SparseDeletionTargets
import RokickiConstant.General.ErrorDistribution
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.Algebra.AlgebraicCard

/-! # Properties inherited by random sparse subsequences of the prime digits -/

open MeasureTheory
namespace RokickiConstant.SparseDeletion

/-- Real numbers read from a subsequence omitting a zero-density set of prime digits. -/
def primeSample (x : ℝ) : Prop :=
  ∃ s : ℕ → ℕ, Sparse s ∧ x = binaryTail (Real.rokickiDigit ∘ s) 0

/-- For any nonatomic law carried by such subsequences, almost every sample is
transcendental and has the same binary normality status as Rokicki's constant. -/
def sampleLaw : Prop :=
  ∀ μ : Measure ℝ, IsProbabilityMeasure μ → NullSingletonClass μ →
    (∀ᵐ x ∂μ, primeSample x) →
    ∀ᵐ x ∂μ, Transcendental ℚ x ∧ (x.IsNormal 2 ↔ Real.rokickiConstant.IsNormal 2)

end RokickiConstant.SparseDeletion
