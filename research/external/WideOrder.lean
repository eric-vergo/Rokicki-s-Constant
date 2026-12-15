/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.WideOrder
import research.WeightedTest
import research.ResidualOrder
import research.FiveSevenths
import research.external.PowerRate
import research.external.MixedSubspace

/-! # Prime order bounds and the two-sided residual in one kernel -/

namespace RokickiConstant.MixedPower

theorem wideOrderLaw_proof : wideOrderLaw :=
  wideOrder_of_rate Stammer.powerRateLaw_proof

theorem reducedResidualOrderLaw_proof : reducedResidualOrderLaw :=
  reducedResidualOrder_of_order wideOrderLaw_proof

theorem weightedLowerLaw_proof : weightedLowerLaw :=
  weightedLower_of_subspace oneFormSubspace_proof

theorem weightedTestLaw_proof : weightedTestLaw :=
  weightedTest_of_lower weightedLowerLaw_proof

end RokickiConstant.MixedPower

#print axioms RokickiConstant.MixedPower.wideOrderLaw_proof
#print axioms RokickiConstant.MixedPower.reducedResidualOrderLaw_proof
#print axioms RokickiConstant.MixedPower.weightedLowerLaw_proof
#print axioms RokickiConstant.MixedPower.weightedTestLaw_proof
