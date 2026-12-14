/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.DeletionPattern
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.LinearAlgebra.Dimension.Finrank

/-! # Rank of arbitrary families of masked differences -/

namespace RokickiConstant.SparseDeletion

/-- Rational coefficients of the independent recurrent coordinates. -/
noncomputable def patternRow {ι : Type} (a : ι → ℕ → Prop) (i : ι)
    (v : {v // recurrent a v}) : ℚ := if v.val i then 1 else 0

/-- The transcendence degree of a finite family is the rank of its recurrent rows. -/
def patternRankLaw : Prop :=
  ∀ {ι : Type} [Fintype ι] (a : ι → ℕ → Prop),
    Algebra.trdeg ℚ (Algebra.adjoin ℚ (Set.range (maskDiff ∘ a))) =
      Module.finrank ℚ (Submodule.span ℚ (Set.range (patternRow a)))

/-- For differences from any chosen reading, subtract its row before taking rank. -/
def relativeRankLaw : Prop :=
  ∀ {ι : Type} [Fintype ι] (a : ι → ℕ → Prop) (j : ι),
    Algebra.trdeg ℚ (Algebra.adjoin ℚ (Set.range (fun i ↦
      primeReading (selector (a i)) - primeReading (selector (a j))))) =
      Module.finrank ℚ (Submodule.span ℚ (Set.range (fun i ↦ patternRow a i - patternRow a j)))

end RokickiConstant.SparseDeletion
