/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseOrbitTargets

/-! # Testing the endpoint of the three-layer estimate -/

namespace RokickiConstant.CrossBase

/-- The arithmetic three-layer predicate alone permits 2895. -/
theorem threeLayers_2895 : threeLayers 2895 := by
  refine ⟨3, 0, 1, 4, 3, 5, 193, ?_⟩
  decide +kernel

set_option maxHeartbeats 500000 in
/-- Every candidate for modulus 193 enters the open middle third
within the first sixteen rotations. -/
theorem not_signedOrbit_193 : ¬ signedOrbit 193 := by
  have h : ∀ b : Fin 65, 0 < b.val → ∃ j : Fin 16,
      193 < 3 * (4 ^ j.val * b.val % 193) ∧ 3 * (4 ^ j.val * b.val % 193) < 386 := by
    decide +kernel
  rintro ⟨b, hb, hq, hs⟩
  obtain ⟨j, h₁, h₂⟩ := h ⟨b, by omega⟩ hb
  change 193 < 3 * (4 ^ j.val * b % 193) at h₁
  change 3 * (4 ^ j.val * b % 193) < 386 at h₂
  have := hs j.val
  omega

end RokickiConstant.CrossBase

#print axioms RokickiConstant.CrossBase.threeLayers_2895
#print axioms RokickiConstant.CrossBase.not_signedOrbit_193
