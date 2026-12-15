/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.external.PrimeLagEvenTransfer
import research.PrimeLagNearLinear
import research.PrimeLagHighWidth

/-! # Equal pairs of each actual digit at near-linear lag cost -/

namespace RokickiConstant.MarkedMoments

theorem Lag.Band.High.sizedLaw_proof (r : ℕ) (hr : 2 ≤ r) : Lag.Band.High.sizedLaw r :=
  Lag.Band.High.sized_of_progressions hr lagProgressions_proof

theorem Lag.Band.evenInput_proof (r : ℕ) (hr : 2 ≤ r) : Lag.Band.evenInput r :=
  Lag.Band.High.evenInput_of_sized hr (Lag.Band.High.sizedLaw_proof r hr)

theorem primeLagEvenLaw_proof (r : ℕ) (hr : 2 ≤ r) : primeLagEvenLaw r :=
  Lag.even_of_input (by omega) (Lag.Band.evenInput_proof r hr)

theorem primeLagNearLinearLaw_proof : primeLagNearLinearLaw :=
  nearLinear_of_even primeLagEvenLaw_proof

theorem fixedLagNearLinearLaw_proof : fixedLagNearLinearLaw :=
  fixedLagNearLinear_of_shell primeLagNearLinearLaw_proof

end RokickiConstant.MarkedMoments
#print axioms RokickiConstant.MarkedMoments.Lag.Band.High.sizedLaw_proof
#print axioms RokickiConstant.MarkedMoments.Lag.Band.evenInput_proof
#print axioms RokickiConstant.MarkedMoments.primeLagEvenLaw_proof
#print axioms RokickiConstant.MarkedMoments.primeLagNearLinearLaw_proof
#print axioms RokickiConstant.MarkedMoments.fixedLagNearLinearLaw_proof
