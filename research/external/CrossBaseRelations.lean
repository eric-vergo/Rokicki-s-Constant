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

/-- Every integer relation between the two values supplies a nonzero residue orbit
inside the permitted range. -/
theorem crossBase_gridObstruction : CrossBase.gridObstruction :=
  CrossBase.gridObstruction_of_runs (consecutivePrimesRuns_four (.inl rfl))
    (consecutivePrimesRuns_four (.inr rfl))

/-- The spacing of the sparse digits divides every doubling period of the odd coefficient. -/
theorem crossBase_periodObstruction : CrossBase.periodObstruction :=
  CrossBase.periodObstruction_of_grid crossBase_gridObstruction

/-- Base four excludes every coefficient with odd part five. -/
theorem not_crossBase_relation_four_five (v : ℕ) (A B : ℤ) (hB : B ≠ 0) :
    ¬CrossBase.relation 2 v 5 A B :=
  CrossBase.not_relation_four_five crossBase_gridObstruction v A B hB

/-- Among even spacings an odd prime-power coefficient requires spacing two and prime three. -/
theorem crossBase_primePowerObstruction : CrossBase.primePowerObstruction :=
  CrossBase.primePowerObstruction_of_grid crossBase_gridObstruction

#print axioms crossBase_primePowerObstruction
#print axioms crossBase_coefficientBound
#print axioms crossBase_gridObstruction
#print axioms crossBase_periodObstruction
#print axioms not_crossBase_relation_four_five

end RokickiConstant.External
