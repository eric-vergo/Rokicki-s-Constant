/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PisotDigits
import research.PisotGolden
import research.external.Shiu

/-! # The classification and binary exclusion with prime runs supplied -/

namespace RokickiConstant.Pisot

variable {K : Type*} [Field K] [NumberField K] {ι : K →+* ℝ} {β : K}

theorem primeLaw_proof (hb : contracts ι β) : primeLaw ι β := by
  intro q _ w
  exact runLaw_proof hb _ (External.shiuHypothesis (Nat.pos_of_neZero q)).exists_run w

theorem digitLaw_proof (hb : contracts ι β) : digitLaw ι β := by
  apply digitLaw_of_runs hb
  intro c hc
  interval_cases c
  · exact (External.consecutivePrimesRuns_four (.inl rfl)).exists_forall_lt_rokickiDigit_eq
      fun _ ↦ Real.rokickiDigit_eq_zero_iff
  · exact (External.consecutivePrimesRuns_four (.inr rfl)).exists_forall_lt_rokickiDigit_eq
      fun _ ↦ Real.rokickiDigit_eq_one_iff

theorem goldenLaw_proof : goldenLaw :=
  goldenLaw_of_digits fun hb ↦ digitLaw_proof hb

end RokickiConstant.Pisot

#print axioms RokickiConstant.Pisot.primeLaw_proof
#print axioms RokickiConstant.Pisot.digitLaw_proof
#print axioms RokickiConstant.Pisot.goldenLaw_proof
