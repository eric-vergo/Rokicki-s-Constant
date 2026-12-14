/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.DeletionIdeal

/-! # Actual mask readings away from the Mahler U-number exception -/

open Real
namespace RokickiConstant.SparseDeletion

/-- The common first coordinate adds the baseline to every mask difference. -/
noncomputable def augmentedRow {ι : Type} (a : ι → ℕ → Prop) (i : ι)
    (j : Option {v // recurrent a v}) : ℚ := j.elim 1 (patternRow a i)

/-- A relation beyond all forced affine equations, or a rank loss after
including the baseline column, forces transcendence and an infinite exponent. -/
def actualMaskLaw : Prop :=
  ¬ (Transcendental ℚ rokickiConstant ∧ unboundedExponent rokickiConstant) →
  ∀ {ι : Type} [Fintype ι] (a : ι → ℕ → Prop),
    let x := fun i ↦ primeReading (selector (a i))
    affineGenerated x ∧ Algebra.trdeg ℚ (Algebra.adjoin ℚ (Set.range x)) =
      Module.finrank ℚ (Submodule.span ℚ (Set.range (augmentedRow a)))

end RokickiConstant.SparseDeletion
