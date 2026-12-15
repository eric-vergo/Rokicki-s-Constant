/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.CarryTileTargets

/-! # A finite obstruction to simultaneous near-integer hits -/

namespace RokickiConstant.MixedPower

theorem tileIdentityLaw_proof : tileIdentityLaw := by
  unfold tileIdentityLaw tileChoices
  decide

theorem tileSeparationLaw_proof : tileSeparationLaw := by
  intro a b c d x ε he h
  obtain ⟨k₀,h₀⟩ := h (0,0,0,0) (by decide)
  obtain ⟨k₁,h₁⟩ := h (0,2,3,1) (by decide)
  obtain ⟨k₂,h₂⟩ := h (1,1,1,1) (by decide)
  obtain ⟨k₃,h₃⟩ := h (1,1,2,0) (by decide)
  obtain ⟨k₄,h₄⟩ := h (1,3,0,2) (by decide)
  norm_num [abs_le] at h₀ h₁ h₂ h₃ h₄
  refine ⟨⟨-2*k₁+2*k₂+2*k₃-2*k₀,?_⟩,⟨-4*k₂+2*k₃+2*k₄,?_⟩,
    ⟨k₁+k₂-k₄-k₀,?_⟩,⟨k₁+5*k₂-4*k₃-k₄-k₀,?_⟩⟩
  all_goals
    push_cast
    rw [abs_le]
    constructor <;> linarith

end RokickiConstant.MixedPower

#print axioms RokickiConstant.MixedPower.tileIdentityLaw_proof
#print axioms RokickiConstant.MixedPower.tileSeparationLaw_proof
