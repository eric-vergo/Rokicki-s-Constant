/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.RaceShellExcursion
import research.ShellDenominator

/-! # Transfer from short races and unbalanced repetitions to all convergents -/

namespace RokickiConstant.Stammer

theorem shellDenominatorTransfer_proof : shellDenominatorTransfer := by
  intro hs hu
  have he := shellExcursion_of_meanSquare hs
  have h := allDenominatorLaw_of_excursion he (unbalancedGridEscape_of_period hu)
  exact ⟨he, h, allConvergentLaw_of_denominator h⟩

end RokickiConstant.Stammer
