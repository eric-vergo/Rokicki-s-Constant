/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.NumberTheory.DirichletCharacter.Basic

/-! # The matrix of a full orbit of finite coefficients -/

open scoped Matrix Matrix.Norms.Frobenius

namespace RokickiConstant

variable {I J K : Type*} [Field K] [CharZero K]

/-- Each column embeds the same list of coefficients after a field automorphism. -/
noncomputable def coefficientMatrix (ι : K →ₐ[ℚ] ℂ) (e : J ≃ (K ≃ₐ[ℚ] K)) (β : I → K) :
    Matrix I J ℂ :=
  Matrix.of fun i j ↦ ι (e j (β i))

variable [Fintype I] [Fintype J]

/-- The full set of errors attained by approximants of rank at most `r`. -/
def rankErrors (A : Matrix I J ℂ) (r : ℕ) : Set ℝ :=
  {δ | ∃ B : Matrix I J ℂ, B.rank ≤ r ∧ ‖A - B‖ = δ}

/-- Equality of the row Gram matrices, ranks and attainable Frobenius errors. -/
def SameRankGeometry (A B : Matrix I J ℂ) : Prop :=
  A * Aᴴ = B * Bᴴ ∧ A.rank = B.rank ∧ ∀ r, rankErrors A r = rankErrors B r

/-- Applying an automorphism after forming the entries only permutes the columns. -/
def coefficientMatrixLaw (ι : K →ₐ[ℚ] ℂ) (e : J ≃ (K ≃ₐ[ℚ] K)) (β : I → K) : Prop :=
  ∀ τ : K ≃ₐ[ℚ] K,
    let A := coefficientMatrix ι e β
    let B := coefficientMatrix (ι.comp τ.toAlgHom) e β
    (∃ p : Equiv.Perm J, B = A.submatrix id p) ∧ SameRankGeometry B A

end RokickiConstant
