/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import RokickiConstant.General.CharacterValues

/-! # Sums of prime character series with prescribed exact order -/

namespace RokickiConstant

variable {q : ℕ} [NeZero q]

/-- Sum of the actual complex readings of the distinct powers of `χ` of order `e`.
The canonical exponents run from zero up to but excluding the order of `χ`. -/
noncomputable def characterOrbitReading (χ : DirichletCharacter ℂ q) (b e : ℕ) : ℂ :=
  ∑ j ∈ (Finset.range (orderOf χ)).filter (fun j ↦ orderOf (χ ^ j) = e),
    ∑' n : ℕ, (χ ^ j) (coprimePrimeUnit q n) / (b : ℂ) ^ (n + 1)

/-- Rational independence of the readings indexed by all positive divisors of the order. -/
def CharacterOrbitRank (χ : DirichletCharacter ℂ q) (b : ℕ) : Prop :=
  LinearIndependent ℚ (fun e : ↥(orderOf χ).divisors ↦ characterOrbitReading χ b e)

end RokickiConstant
