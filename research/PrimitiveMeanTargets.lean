/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-! # Primitive character estimate used by the prime-modulus projection -/

open Finset Real
namespace RokickiConstant.MarkedMoments

/-- Strictly positive integer endpoints include the upper endpoint. -/
noncomputable def mangoldtTwist {d : ℕ} (χ : DirichletCharacter ℂ d) (y : ℕ) : ℂ :=
  ∑ k ∈ Icc 1 y, χ k * (ArithmeticFunction.vonMangoldt k : ℂ)

/-- Unweighted mass over primitive characters at one conductor. -/
noncomputable def primitiveMass (E : ∀ d, DirichletCharacter ℂ d → ℝ) (d : ℕ) : ℝ :=
  letI : Fintype {χ : DirichletCharacter ℂ d // χ.IsPrimitive} := Fintype.ofFinite _
  ∑ χ : {χ : DirichletCharacter ℂ d // χ.IsPrimitive}, E d χ.val

/-- The four terms of Akbary–Hambrook (1.1), in real variables. -/
noncomputable def primitiveScale (x Q : ℝ) : ℝ :=
  let t := x ^ (1/3 : ℝ)
  (4*x + 2 * sqrt x * Q^2 + 6*t^2*(Q * sqrt Q) + 5*(sqrt x * t)*Q) *
    (log x ^ 3 * sqrt (log x))

/-- Uniform bounds for all endpoints, with no weights on the conductors. -/
def primitiveMeanLaw : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x Q : ℕ, 4 ≤ x → (Q : ℝ) ≤ sqrt x →
    ∃ E : ∀ d, DirichletCharacter ℂ d → ℝ,
      (∀ d χ, 0 ≤ E d χ) ∧
      (∀ d (χ : DirichletCharacter ℂ d), χ.IsPrimitive → ∀ y ∈ Icc 2 x,
        ‖mangoldtTwist χ y‖ ≤ E d χ) ∧
      ∑ d ∈ Icc 1 Q, primitiveMass E d ≤ C * primitiveScale x Q

end RokickiConstant.MarkedMoments
