/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude (Anthropic), OpenAI Codex
-/
import research.CrossBaseTwoScale
import research.external.Shiu

/-! # The two-scale obstruction for sparse coefficient 341, for the actual prime digits -/

namespace RokickiConstant.External

/-- In a base-four relation whose sparse coefficient has odd part 341, the binary coefficient is
divisible by 31. -/
theorem crossBase_coefficient341Obstruction : CrossBase.coefficient341Obstruction :=
  CrossBase.coefficient341Obstruction_of_runs (consecutivePrimesRuns_four (.inl rfl))
    (consecutivePrimesRuns_four (.inr rfl))

/-- In the same relation, three times the integer intercept is a residue modulo 31 with exactly
three ones among its five bits. -/
theorem crossBase_coefficient341InterceptObstruction :
    CrossBase.coefficient341InterceptObstruction :=
  CrossBase.coefficient341InterceptObstruction_of_runs (consecutivePrimesRuns_four (.inl rfl))
    (consecutivePrimesRuns_four (.inr rfl))

#print axioms crossBase_coefficient341Obstruction
#print axioms crossBase_coefficient341InterceptObstruction

end RokickiConstant.External
