/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude (Anthropic), OpenAI Codex
-/
import research.CrossBaseRepunitTwoScale
import research.external.Shiu

/-! # A common prime divisor forced by a repunit sparse coefficient -/

namespace RokickiConstant.External

/-- For a prime length `L > 2^k-1`, a relation with sparse repunit coefficient
forces the binary coefficient to share a prime factor with `2^L-1`. -/
theorem crossBase_repunitBinaryCoefficientObstruction :
    CrossBase.repunitBinaryCoefficientObstruction :=
  CrossBase.repunitBinaryCoefficientObstruction_of_runs (consecutivePrimesRuns_four (.inl rfl))
    (consecutivePrimesRuns_four (.inr rfl))

#print axioms crossBase_repunitBinaryCoefficientObstruction

end RokickiConstant.External
