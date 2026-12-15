/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.DigitArc
import RokickiConstantPNT.DigitDensity

/-! # The boundary profile of the odd-prime series defining Rokicki's constant -/

namespace RokickiConstant

theorem halfDigitMean_proof : halfDigitMean := PNT.tendsto_rokickiDigit_mean

theorem digitProfileLaw_proof : digitProfileLaw := digitProfile_of_density halfDigitMean_proof

theorem digitEnergyLaw_proof : digitEnergyLaw := digitEnergy_of_density halfDigitMean_proof

theorem digitArcLaw_proof : digitArcLaw := digitArc_of_density halfDigitMean_proof

theorem digitQuarterLaw_proof : digitQuarterLaw := digitQuarter_of_arc digitArcLaw_proof

end RokickiConstant

#print axioms RokickiConstant.halfDigitMean_proof
#print axioms RokickiConstant.digitProfileLaw_proof
#print axioms RokickiConstant.digitEnergyLaw_proof
#print axioms RokickiConstant.digitArcLaw_proof
#print axioms RokickiConstant.digitQuarterLaw_proof
