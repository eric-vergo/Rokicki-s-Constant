/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CharacterTraceComplex
import research.CharacterSubgroupTargets

/-! # Rational synthesis from traces of all character orbits -/

namespace RokickiConstant

variable {q b : ℕ} [NeZero q]

/-- The trace transform on rational weight functions. Each cyclic subgroup contributes
one coefficient in the cyclotomic field of a generator. -/
def FullCharacterTraceSynthesis {I : Type*} [Fintype I]
    (h : I → ℕ) (ψ : (i : I) → DirichletCharacter (complexCharacterField (h i)) q) : Prop :=
  Function.Bijective fun β : (i : I) → complexCharacterField (h i) ↦
    fun u : (ZMod q)ˣ ↦ ∑ i, Algebra.trace ℚ (complexCharacterField (h i)) (β i * ψ i u)

/-- Adding a rational multiple of one vanishes exactly when every residue-class
weight is the same compensating rational constant. -/
def FullCharacterTraceRelation {I : Type*} [Fintype I]
    (h : I → ℕ) (ψ : (i : I) → DirichletCharacter (complexCharacterField (h i)) q)
    (b : ℕ) : Prop :=
  ∀ (a : ℚ) (β : (i : I) → complexCharacterField (h i)),
    (a : ℝ) + ∑ i, characterTraceReading (β i) (ψ i) b = 0 ↔
      ∀ u : (ZMod q)ˣ, ∑ i, Algebra.trace ℚ (complexCharacterField (h i)) (β i * ψ i u) =
        -a * ((b : ℚ) - 1)

end RokickiConstant
