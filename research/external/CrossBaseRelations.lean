/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseRelations
import research.external.Shiu

/-! # A coefficient obstruction for the actual binary and sparse-base values -/

namespace RokickiConstant.External

/-- In every integer relation with the binary value, the odd part of the sparse-base
coefficient is at least the sparse base minus one. -/
theorem crossBase_coefficientBound : CrossBase.coefficientBound :=
  CrossBase.coefficientBound_of_runs (consecutivePrimesRuns_four (.inl rfl))
    (consecutivePrimesRuns_four (.inr rfl))

#print axioms crossBase_coefficientBound

end RokickiConstant.External
