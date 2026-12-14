/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.DeletionRational

/-! # Exact Mahler type forced by an algebraic reading -/

open Filter Real Polynomial
namespace RokickiConstant.SparseDeletion

/-- A uniform lower bound for smaller-degree polynomial evaluations, for
all sufficiently large height bounds. -/
def finiteAt (α : ℝ) (e M : ℕ) : Prop :=
  ∀ᶠ H : ℕ in atTop, ∀ P : ℤ[X], P ≠ 0 → P.natDegree ≤ e →
    (∀ i, |P.coeff i| ≤ (H : ℤ)) →
    1 / (H : ℝ)^M ≤ |P.eval₂ (Int.castRingHom ℝ) α|

/-- The index is the least positive degree at which the exponent is infinite. -/
def exactType (α : ℝ) (d : ℕ) : Prop :=
  Transcendental ℚ α ∧ 0 < d ∧ infiniteAt α d ∧
    ∀ e < d, finiteAt α e (4 * d^2 * e + 2*d)

/-- Any one algebraic reading on this schedule determines the exact U-index. -/
def exactCriterion : Prop :=
  ∀ a : ℕ → Prop, IsAlgebraic ℚ (primeReading (selector a)) →
    exactType rokickiConstant (minpoly ℚ (primeReading (selector a))).natDegree

end RokickiConstant.SparseDeletion
