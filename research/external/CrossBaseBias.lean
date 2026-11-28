/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseBiasLimit
import research.external.CrossBaseIrrationality

/-! # The distinct-failure bias for the original odd primes -/

namespace RokickiConstant.External

/-- The actual prime expression is irrational at each dyadic radix, decreases strictly
from a value below one half, and converges to twice the original constant minus one. -/
theorem distinctFailureBiasLaw : CrossBase.distinctFailureBiasLaw :=
  CrossBase.distinctFailureBiasLaw_of_signedDyadic crossBase_signedDyadicIrrationality

end RokickiConstant.External

#print axioms RokickiConstant.External.distinctFailureBiasLaw
