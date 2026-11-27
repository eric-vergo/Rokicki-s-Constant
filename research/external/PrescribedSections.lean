/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PrescribedSections
import research.external.ReplacementSectionFamily

/-! # Prescribed prime sections throughout an attainable interval, unconditionally -/

namespace RokickiConstant.External

/-- There is a whole interval of attainable sums after any finite list of initial bit sections
is fixed to the actual prime values. All sections from depth two are independent with one. -/
theorem interval_with_prescribed_prime_sections :
    ErdosResidueTargets.intervalWithPrescribedSections :=
  ErdosResidueTargets.intervalWithPrescribedSections_of_primeSections
    linearIndependent_erdos_bitSection

#print axioms interval_with_prescribed_prime_sections

end RokickiConstant.External
