/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Tactic

/-! # Positive rational sixth powers over the sixth cyclotomic base -/

namespace RokickiConstant.SexticNonresidue

/-- The rational quadratic algebra with basis one and a square root of −3. -/
abbrev EisensteinRat := QuadraticAlgebra ℚ (-3) 0

/-- A positive rational sixth power in the imaginary quadratic base has a
rational sixth root. -/
def positiveSixthDescent : Prop :=
  ∀ {r : ℚ}, 0 < r → ∀ z : EisensteinRat, z^6 = QuadraticAlgebra.C r → ∃ a : ℚ, a^6 = r

end RokickiConstant.SexticNonresidue
