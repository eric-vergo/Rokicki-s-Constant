/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.ShellDenominator
import research.external.UnbalancedDenominator

/-! # Reducing quantitative odd-part growth to the local excess alone -/

namespace RokickiConstant.Stammer

theorem shellDenominator_of_excursion (h : shellExcursion) :
    allDenominatorLaw ∧ allConvergentLaw := by
  have hd := allDenominatorLaw_of_excursion h unbalancedGridEscape_proof
  exact ⟨hd, allConvergentLaw_of_denominator hd⟩

end RokickiConstant.Stammer
