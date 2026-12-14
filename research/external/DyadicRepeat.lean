/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.external.MixedSubspace
import research.DyadicRepeat

/-! # Early repetitions and low complexity suffice for the original value -/

open Real
namespace RokickiConstant.MixedPower

theorem transcendental_of_earlyRepeats (h : earlyRepeats) :
    Transcendental ℚ rokickiConstant :=
  mixedOccurrenceLaw_proof (repeatApproximationLaw_proof h)

theorem repeatTestLaw_proof : repeatTestLaw :=
  ⟨transcendental_of_earlyRepeats, fun h ↦
    transcendental_of_earlyRepeats (earlyRepeats_of_linearSubsequence h)⟩

end RokickiConstant.MixedPower

#print axioms RokickiConstant.MixedPower.repeatTestLaw_proof
