/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import TauCeti.NumberTheory.DiophantineApproximation.Subspace.ApproxProd
import Mathlib.NumberTheory.Height.NumberField

/-! # The exact rational instance required from Tau Ceti -/

open NumberField Finset Module
open TauCeti.NumberField (approxProd)
namespace RokickiConstant.MixedPower

/-- Rational points, one common real coefficient field, all infinite places,
and a fixed finite selection of nonarchimedean places. -/
def rationalPlaceLaw : Prop :=
  ∀ (ι : Type) [Fintype ι] [Nontrivial ι] (F : IntermediateField ℚ ℝ) [NumberField F]
    (V : Finset (FinitePlace ℚ)) (w : AbsoluteValue ℚ ℝ → AbsoluteValue F ℝ)
    (L : AbsoluteValue ℚ ℝ → ι → Dual F (ι → F)),
    (∀ v : InfinitePlace ℚ, (w v.val).LiesOver v.val) →
    (∀ v ∈ V, (w v.val).LiesOver v.val) →
    (∀ v : InfinitePlace ℚ, LinearIndependent F (L v.val)) →
    (∀ v ∈ V, LinearIndependent F (L v.val)) →
    ∀ η : ℝ, 0 < η → ∃ T : Finset (Submodule ℚ (ι → ℚ)), (∀ W ∈ T, W ≠ ⊤) ∧
      ∀ x : ι → ℚ, x ≠ 0 →
        approxProd univ V w L x ≤ Height.mulHeight x ^ (-(Fintype.card ι : ℝ) - η) →
        ∃ W ∈ T, x ∈ W

end RokickiConstant.MixedPower
