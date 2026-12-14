/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PowerDenominator
import research.external.PowerExcursion
import research.external.DyadicPrimeDeficit

/-! # Closed period and denominator bounds for the original constant -/

namespace RokickiConstant.Stammer

theorem powerDigitLaw_proof : powerDigitLaw :=
  powerDigit_of_excursion (powerContainment_of_deficit tendsto_dyadicPrimeDeficit_atTop)
    MarkedMoments.powerExcursionLaw_proof

theorem powerOrderLaw_proof : powerOrderLaw :=
  powerOrder_of_digit powerDigitLaw_proof

theorem powerDenominatorLaw_proof : powerDenominatorLaw :=
  powerDenominator_of_order powerOrderLaw_proof

theorem powerConvergentLaw_proof : powerConvergentLaw :=
  powerConvergent_of_denominator powerDenominatorLaw_proof

end RokickiConstant.Stammer

#print axioms RokickiConstant.Stammer.powerDigitLaw_proof
#print axioms RokickiConstant.Stammer.powerOrderLaw_proof
#print axioms RokickiConstant.Stammer.powerDenominatorLaw_proof
#print axioms RokickiConstant.Stammer.powerConvergentLaw_proof
