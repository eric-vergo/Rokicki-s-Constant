/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CharacterSubgroupTargets

/-! # Rational-valued combinations of all characters of one modulus -/

namespace RokickiConstant

/-- A rational linear combination of the complex characters is rational at every reduced
residue if and only if coefficients agree on generators of the same cyclic subgroup. -/
def CharacterRationalWeightClassification (q : ℕ) : Prop :=
  ∀ c : DirichletCharacter ℂ q → ℚ,
    (∀ u : (ZMod q)ˣ, ∃ r : ℚ, (r : ℂ) = ∑ χ : DirichletCharacter ℂ q, (c χ : ℂ) * χ u) ↔
    ∀ χ ψ, Subgroup.zpowers χ = Subgroup.zpowers ψ → c χ = c ψ

end RokickiConstant
