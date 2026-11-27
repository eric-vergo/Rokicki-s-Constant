/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import RokickiConstant.General.CharacterValues
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots

/-! # Rational coordinates of a prime character series -/

namespace RokickiConstant

variable {K ι : Type*} [Field K] [CharZero K] {q : ℕ} [NeZero q]

/-- The real series of the rational basis coordinates of character values at the successive
primes coprime to the modulus. The extra index records the scalar constant one. -/
noncomputable def characterCoordinatesWithOne (e : Module.Basis ι ℚ K)
    (χ : DirichletCharacter K q) (b : ℕ) (j : Option ι) : ℝ :=
  j.elim 1 fun i ↦ Real.weightedResidueConstant q b fun u ↦ e.repr (χ u) i

/-- Independence of the constant and all rational coordinate readings of one character. -/
def CharacterCoordinateRank (e : Module.Basis ι ℚ K) (χ : DirichletCharacter K q) (b : ℕ) : Prop :=
  LinearIndependent ℚ (characterCoordinatesWithOne e χ b)

end RokickiConstant
