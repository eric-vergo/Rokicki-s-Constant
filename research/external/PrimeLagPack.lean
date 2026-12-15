/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.external.PrimeLagNearLinear
import research.PrimeLagPackQuantile
import research.PrimeLagPackBad

/-! # Unconditional prime-lag quantiles and structure of exceptional lags -/

namespace RokickiConstant.MarkedMoments.Lag.Packing

theorem coreLaw_proof : coreLaw :=
  core_of_nearLinear lagProgressions_proof primeLagNearLinearLaw_proof

theorem quantileLaw_proof : quantileLaw := quantile_of_core coreLaw_proof

theorem prefixQuantileLaw_proof : prefixQuantileLaw := prefix_of_quantile quantileLaw_proof

theorem badCoreLaw_proof : badCoreLaw := badCore_of_core coreLaw_proof

theorem fewBadLaw_proof : fewBadLaw := fewBad_of_badCore badCoreLaw_proof

theorem commonLaw_proof : commonLaw := common_of_badCore badCoreLaw_proof

#print coreLaw
#print quantileLaw
#print prefixQuantileLaw
#print badCoreLaw
#print fewBadLaw
#print commonLaw

end RokickiConstant.MarkedMoments.Lag.Packing

#print axioms RokickiConstant.MarkedMoments.Lag.Packing.coreLaw_proof
#print axioms RokickiConstant.MarkedMoments.Lag.Packing.quantileLaw_proof
#print axioms RokickiConstant.MarkedMoments.Lag.Packing.prefixQuantileLaw_proof
#print axioms RokickiConstant.MarkedMoments.Lag.Packing.badCoreLaw_proof
#print axioms RokickiConstant.MarkedMoments.Lag.Packing.fewBadLaw_proof
#print axioms RokickiConstant.MarkedMoments.Lag.Packing.commonLaw_proof
