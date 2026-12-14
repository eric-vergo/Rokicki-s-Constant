/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.DeletionConvergence
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-! # Excluding polynomial formulas for the baseline on fixed denominator grids -/

open Filter Real
namespace RokickiConstant.SparseDeletion

/-- The fixed-grid estimate at the single quadratic threshold. -/
def gridEscape : Prop :=
  ∀ q : ℕ, 0 < q → ∀ᶠ n : ℕ in atTop, ∀ a : ℤ,
    1 / ((q : ℝ) * 2 ^ n) ^ 2 < |rokickiConstant - a / ((q : ℝ) * 2 ^ n)|

/-- Even allowing every mask at once, no rational polynomial in the
differences from the baseline gives the baseline. -/
def deletionPolynomialLaw : Prop :=
  primeReading baseline ∉ Algebra.adjoin ℚ
    (Set.range (fun a ↦ primeReading (selector a) - primeReading baseline))

/-- The baseline, one, and the readings of every infinite path are jointly
linearly independent over the rationals. -/
def deletionLinearLaw : Prop :=
  LinearIndependent ℚ (fun o : Option (Option (ℕ → ℕ)) ↦
    o.elim (primeReading baseline) (fun i ↦ i.elim 1 pathReading))

end RokickiConstant.SparseDeletion
