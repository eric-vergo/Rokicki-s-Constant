/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CommonModulusTargets
import RokickiConstant.General.CharacterValues

/-! # Joint rational rank of native signed prime readings -/

namespace RokickiConstant

/-- Independence of one and the native signed prime readings of an indexed family. -/
def NativeQuadraticRank {ι : Type*} (q : ι → ℕ) [∀ i, NeZero (q i)]
    (χ : ∀ i, DirichletCharacter ℚ (q i)) (b : ℕ) : Prop :=
  LinearIndependent ℚ (fun j : Option ι ↦ j.elim 1
    (fun i ↦ Real.weightedResidueConstant (q i) b (fun u ↦ χ i u)))

end RokickiConstant
