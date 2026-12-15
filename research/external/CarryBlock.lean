/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.CarryBlock
import research.external.MixedSubspace

/-! # Transcendence from early weighted collisions among the prime digits -/

open Real
namespace RokickiConstant.MixedPower

theorem transcendental_of_carryHits {b : ℕ} (hb : 2 ≤ b) (h : carryHits b) :
    Transcendental ℚ (rokickiConstantBase b) :=
  transcendental_of_mixed (irrational_rokickiConstantBase hb)
    (carryApproximationLaw_proof b hb h)

theorem carryTestLaw_proof : carryTestLaw := by
  refine ⟨fun h ↦ ?_,transcendental_of_carryHits (by decide),?_⟩
  · simpa only [rokickiConstantBase_two] using transcendental_of_carryHits le_rfl h
  · intro h r s he ha
    apply transcendental_of_carryHits (by decide : 2 ≤ 4) h
    rw [he]
    have halg (x : ℚ) : IsAlgebraic ℚ (x:ℝ) := by
      simpa using (isAlgebraic_algebraMap (A := ℝ) x)
    exact (halg r).add ((halg s).mul ha)

end RokickiConstant.MixedPower

#print axioms RokickiConstant.MixedPower.transcendental_of_carryHits
#print axioms RokickiConstant.MixedPower.carryTestLaw_proof
