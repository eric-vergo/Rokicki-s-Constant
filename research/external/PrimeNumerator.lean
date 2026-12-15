/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.external.PrimeTemplateSigned
import research.PrimeNumerator

/-! # Linear complexity of shifted numerators for the prime digits -/

namespace RokickiConstant.MarkedMoments.Lag.Template

theorem fixedNumeratorLaw_proof : fixedNumeratorLaw :=
  fixedNumeratorLaw_of_signed signedLaw_proof

theorem binaryNumeratorLaw_proof : binaryNumeratorLaw :=
  binaryNumeratorLaw_of_fixed fixedNumeratorLaw_proof

end RokickiConstant.MarkedMoments.Lag.Template

#print axioms RokickiConstant.MarkedMoments.Lag.Template.fixedNumeratorLaw_proof
#print axioms RokickiConstant.MarkedMoments.Lag.Template.binaryNumeratorLaw_proof
