/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.DigitModeLower
import research.external.PrimeLagNearLinear

/-! # Simultaneous lower bounds for the actual prime series -/

open Filter
namespace RokickiConstant

theorem digitUniformModeLaw_proof : digitUniformModeLaw := by
  apply uniformMode_of_shell
  intro ε hε
  obtain ⟨c,hc,hs⟩ := MarkedMoments.primeLagNearLinearLaw_proof ε hε
  refine ⟨c,hc,fun A hA ↦ ?_⟩
  filter_upwards [hs A hA] with n hn d hd hh
  exact hn d hd hh 1 le_rfl

theorem digitModeLowerLaw_proof (ε : ℝ) (hε : 0 < ε) : digitModeLowerLaw (1+ε) :=
  fixedMode_of_uniform digitUniformModeLaw_proof ε hε

end RokickiConstant

#print axioms RokickiConstant.digitUniformModeLaw_proof
#print axioms RokickiConstant.digitModeLowerLaw_proof
