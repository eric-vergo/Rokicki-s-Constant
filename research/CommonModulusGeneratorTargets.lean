/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CharacterSubgroupTargets
import research.CommonModulusTargets

/-! # Character generator readings across native moduli -/

namespace RokickiConstant

/-- The cyclic subgroup of the full common dual induced by a native cyclic character subgroup. -/
noncomputable def liftCharacterSubgroup {q Q : ℕ} (hq : q ∣ Q) (C : CharacterCyclicSubgroup q) :
    CharacterCyclicSubgroup Q :=
  ⟨C.val.map (DirichletCharacter.changeLevel hq), by
    obtain ⟨χ, hχ⟩ := C.property
    exact ⟨DirichletCharacter.changeLevel hq χ, by rw [← hχ, MonoidHom.map_zpowers]⟩⟩

/-- The common-level generator reading has the same tail as its native version with the
exceptional-prime scaling, up to a rational number. -/
def NativeGeneratorTransfer {q Q : ℕ} [NeZero q] [NeZero Q] (hq : q ∣ Q) (b : ℕ)
    (C : CharacterCyclicSubgroup q) : Prop :=
  ∃ r : ℚ, characterGeneratorReading b C = (r : ℂ) +
    ((1 / (b : ℚ) ^ exceptionalPrimeCount q Q : ℚ) : ℂ) *
      characterGeneratorReading b (liftCharacterSubgroup hq C)

end RokickiConstant
