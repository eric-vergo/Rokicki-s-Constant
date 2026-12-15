/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagPower
import research.external.PrimeLagReal

/-! # Near-quadratic lower bounds for both equal prime digit pairs -/

namespace RokickiConstant.MarkedMoments

theorem primeLagPowerLaw_proof : primeLagPowerLaw :=
  Lag.power_of_progressions lagProgressions_proof

end RokickiConstant.MarkedMoments
#print axioms RokickiConstant.MarkedMoments.primeLagPowerLaw_proof
