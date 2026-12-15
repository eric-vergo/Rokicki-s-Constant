/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.external.Pisot
import research.PisotField
import research.PisotRelation

/-! # The quadratic exclusion and the only field-linear relation -/

namespace RokickiConstant.Pisot

theorem quadraticLaw_proof : quadraticLaw :=
  quadraticLaw_of_golden goldenLaw_proof

theorem relationLaw_proof {K : Type*} [Field K] [NumberField K]
    {ι : K →+* ℝ} {β : K} (hb : contracts ι β) : relationLaw ι β :=
  relationLaw_of_prime hb.2.1 (primeLaw_proof hb)

end RokickiConstant.Pisot

#print axioms RokickiConstant.Pisot.quadraticLaw_proof
#print axioms RokickiConstant.Pisot.relationLaw_proof
