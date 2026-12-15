/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseLocalPrefix
import research.external.CrossBaseRelations

/-! # Dyadic exponent lower bounds on the actual prime stream -/

namespace RokickiConstant.External

/-- The respective bounds are t ≥ 12283 for the sum and t ≥ 12285
for the difference, uniformly over all odd denominator factors. -/
theorem three_mul_add_sub_digitSeries_fourth_local_prefix : CrossBase.localPrefixRestriction :=
  CrossBase.Sync.localPrefixRestriction_of_runs
    ((consecutivePrimesRuns_four (.inl rfl)).exists_forall_lt_rokickiDigit_eq
      fun _ ↦ Real.rokickiDigit_eq_zero_iff)
    ((consecutivePrimesRuns_four (.inr rfl)).exists_forall_lt_rokickiDigit_eq
      fun _ ↦ Real.rokickiDigit_eq_one_iff)

end RokickiConstant.External

#print axioms RokickiConstant.External.three_mul_add_sub_digitSeries_fourth_local_prefix
