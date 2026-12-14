/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.DeletionAlgebraicTargets
import Mathlib.Algebra.Polynomial.Degree.Operations

/-! # Mahler's U-number criterion for a dependence among the prime readings -/

open Polynomial Real
namespace RokickiConstant.SparseDeletion

/-- At one fixed positive degree bound, arbitrarily large height bounds
give nonzero polynomial values smaller than every prescribed inverse power.
The bound H need not equal the largest coefficient. -/
def unboundedExponent (α : ℝ) : Prop :=
  ∃ d : ℕ, 0 < d ∧ ∀ M N : ℕ, ∃ H : ℕ, N + 2 ≤ H ∧ ∃ P : ℤ[X],
    P.natDegree ≤ d ∧ (∀ i, |P.coeff i| ≤ (H : ℤ)) ∧
    0 < |P.eval₂ (Int.castRingHom ℝ) α| ∧
    |P.eval₂ (Int.castRingHom ℝ) α| < 1 / (H : ℝ) ^ M

/-- A nonzero rational polynomial relation in the fixed readings would
force the original real number to be a Mahler U-number. -/
def mahlerCriterion : Prop :=
  ¬ AlgebraicIndependent ℚ (fun o : Option (ℕ → ℕ) ↦
    o.elim (primeReading baseline) pathReading) →
    Transcendental ℚ rokickiConstant ∧ unboundedExponent rokickiConstant

end RokickiConstant.SparseDeletion
