/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.external.PrimeTemplate
import research.PrimeTemplateChange
import research.PrimeTemplateFixed

/-! # Changes in the expansion of Rokicki's constant minus a rational -/

namespace RokickiConstant.MarkedMoments.Lag.Template

theorem changeLaw_proof : changeLaw := changeLaw_of_grid gridLaw_proof

theorem fixedChangeLaw_proof : fixedChangeLaw := fixedChangeLaw_of_change changeLaw_proof

end RokickiConstant.MarkedMoments.Lag.Template

#print axioms RokickiConstant.MarkedMoments.Lag.Template.changeLaw_proof
#print axioms RokickiConstant.MarkedMoments.Lag.Template.fixedChangeLaw_proof
