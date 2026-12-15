/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.MixedBox
import research.MixedArea
import research.external.MixedCluster
import research.external.MixedShiftSize

/-! # Counting mixed returns of the original value at their actual tolerances -/

namespace RokickiConstant.MixedPower

theorem mixedBoxLaw_proof : mixedBoxLaw :=
  mixedBox_of_size mixedClusterLaw_proof jointSizeLaw_proof

end RokickiConstant.MixedPower

#print axioms RokickiConstant.MixedPower.mixedBoxLaw_proof
