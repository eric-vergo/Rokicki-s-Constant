/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagReal
import research.external.PrimeLag

/-! # Lower density on the actual prime digits -/

namespace RokickiConstant.MarkedMoments

theorem primeLagRealLaw_proof : primeLagRealLaw := Lag.real_powers primeLagLaw_proof

theorem fixedLagLaw_proof : fixedLagLaw := Lag.prefix_lower primeLagLaw_proof

end RokickiConstant.MarkedMoments

#print axioms RokickiConstant.MarkedMoments.primeLagRealLaw_proof
#print axioms RokickiConstant.MarkedMoments.fixedLagLaw_proof
