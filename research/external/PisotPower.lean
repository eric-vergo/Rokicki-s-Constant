/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.external.Pisot
import research.PisotPower

/-! # Positive reciprocal powers with the prime inputs supplied -/

namespace RokickiConstant.Pisot

theorem powerLaw_proof {K : Type*} [Field K] [NumberField K]
    {ι : K →+* ℝ} {β : K} (hb : contracts ι β) : powerLaw ι β :=
  powerLaw_of_digits hb fun _ hc ↦ digitLaw_proof hc

theorem goldenPowerLaw_proof : goldenPowerLaw :=
  goldenPowerLaw_of_power fun hb ↦ powerLaw_proof hb

end RokickiConstant.Pisot

#print axioms RokickiConstant.Pisot.powerLaw_proof
#print axioms RokickiConstant.Pisot.goldenPowerLaw_proof
