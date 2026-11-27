/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.ErdosResidueTargets
import research.external.ErdosPrimeSeries

/-! # A rational weighted sum whose finite-bit sections are irrational

A single replacement sequence works at every bit depth. It agrees with every prime modulo four
and eventually with the primes modulo each fixed positive modulus.
-/

namespace RokickiConstant.External

/-- Every diverging displacement allowance permits a rational limit of irrational sections. -/
theorem exists_rational_limit_irrational_sections :
    ErdosResidueTargets.rationalLimitIrrationalSections :=
  ErdosResidueTargets.rationalLimitIrrationalSections_of_primeSections
    fun _ hk ↦ irrational_erdos_bitSection hk

#print axioms exists_rational_limit_irrational_sections
#print axioms ErdosResidueTargets.dyadicSectionShift_proof
#print axioms ErdosResidueTargets.tendsto_replacementSection

end RokickiConstant.External
