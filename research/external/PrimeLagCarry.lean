/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.external.PrimeLagNearLinear
import research.PrimeLagCarry

/-! # Binary shells of shifted sums on the actual primes -/

namespace RokickiConstant.MarkedMoments.Lag.Add

theorem digitLaw_proof : digitLaw := digitLaw_of_pairs primeLagNearLinearLaw_proof

theorem rationalLaw_proof : rationalLaw := rationalLaw_of_digits digitLaw_proof

end RokickiConstant.MarkedMoments.Lag.Add

#print axioms RokickiConstant.MarkedMoments.Lag.Add.digitLaw_proof
#print axioms RokickiConstant.MarkedMoments.Lag.Add.rationalLaw_proof
