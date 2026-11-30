/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.external.TenthPositiveSplitting
import research.external.TenthLeastValues
import research.CrossBaseBias

/-! # The true tenth-power least-nonresidue law and its strict comparison -/

namespace RokickiConstant.TenthNonresidue

/-- Exactly one fortieth of prime moduli admit the tenth roots of unity and a tenth root of two. -/
theorem eligibility_density : RelativePrimeDensity.HasDensity Nat.Prime eligible (1 / 40) := by
  have h := tenthSplitting 0 Fin.elim0 (fun i ↦ Fin.elim0 i)
  simpa [correction] using h

/-- On tenth-power eligible prime moduli, the least nonsquare lies in class three
with probability twice ρ minus one half. Conditional on distinct first failures
the probability drops and stays above one half. -/
theorem leastValueBiasLaw_proof : leastValueBiasLaw :=
  leastValueBiasLaw_of_splitting tenthSplitting

/-- Both inequalities for the strict conditional probability on the eligible population. -/
theorem half_lt_strict_lt_baseline :
    1 / 2 < 45 / 11 * (Real.rokickiConstant - 5 * Real.rokickiConstantBase 10) ∧
      45 / 11 * (Real.rokickiConstant - 5 * Real.rokickiConstantBase 10) <
        2 * Real.rokickiConstant - 1 / 2 := by
  obtain ⟨hb, hs⟩ := CrossBase.correctedTenthIntervals
  exact ⟨lt_of_lt_of_le (by norm_num) hs.1, lt_of_le_of_lt hs.2 (lt_of_lt_of_le (by norm_num) hb.1)⟩

end RokickiConstant.TenthNonresidue

#print axioms RokickiConstant.TenthNonresidue.eligibility_density
#print axioms RokickiConstant.TenthNonresidue.leastValueBiasLaw_proof
#print axioms RokickiConstant.TenthNonresidue.half_lt_strict_lt_baseline
