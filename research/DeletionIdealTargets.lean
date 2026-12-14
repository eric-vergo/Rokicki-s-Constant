/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.DeletionRank

/-! # Rational relation ideals for finite families of differences -/

open MvPolynomial
namespace RokickiConstant.SparseDeletion

/-- Every relation is a polynomial combination of rational affine relations. -/
def affineGenerated {ι : Type} (x : ι → ℝ) : Prop :=
  ∀ P : MvPolynomial ι ℚ, aeval x P = 0 ↔
    P ∈ Ideal.span {Q : MvPolynomial ι ℚ | Q.totalDegree ≤ 1 ∧ aeval x Q = 0}

/-- All absolute and relative mask differences have affine-generated relation ideals. -/
def patternIdealLaw : Prop :=
  ∀ {ι : Type} [Fintype ι] (a : ι → ℕ → Prop),
    affineGenerated (maskDiff ∘ a) ∧ ∀ j, affineGenerated (fun i ↦
      primeReading (selector (a i)) - primeReading (selector (a j)))

end RokickiConstant.SparseDeletion
