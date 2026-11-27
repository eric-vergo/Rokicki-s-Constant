/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CharacterOrbitTargets
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality

/-! # Generator sums over cyclic subgroups of the full character group -/

namespace RokickiConstant

/-- The cyclic subgroups of the group of all complex Dirichlet characters of a fixed modulus. -/
noncomputable abbrev CharacterCyclicSubgroup (q : ℕ) :=
  Set.range (@Subgroup.zpowers (DirichletCharacter ℂ q) _)

/-- The sum of the prime readings of precisely the generators of a cyclic character subgroup. -/
noncomputable def characterGeneratorReading {q : ℕ} [NeZero q] (b : ℕ)
    (C : CharacterCyclicSubgroup q) : ℂ := by
  classical
  exact ∑ χ : DirichletCharacter ℂ q with Subgroup.zpowers χ = C.val,
    ∑' n : ℕ, χ (coprimePrimeUnit q n) / (b : ℂ) ^ (n + 1)

/-- Independence over the rationals of the full modulus family of generator sums. -/
def CharacterGeneratorRank (q b : ℕ) [NeZero q] : Prop :=
  LinearIndependent ℚ (characterGeneratorReading (q := q) b)

end RokickiConstant
