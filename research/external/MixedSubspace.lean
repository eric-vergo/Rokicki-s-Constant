/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.external.MixedConsequences
import research.RothFiniteness
import research.MixedReturn
import TauCeti.NumberTheory.DiophantineApproximation.Subspace.Theorem

/-! # Applying the Subspace Theorem with algebraic coefficients -/

open NumberField Finset Real
namespace RokickiConstant.MixedPower
open ThirdGrid

theorem rationalPlaceLaw_proof : rationalPlaceLaw := by
  intro ι _ _ F _ V w L hr hf hLr hLf η hη
  exact TauCeti.NumberField.exists_finset_submodule_of_approxProd_le_extension
    univ V w (fun v _ ↦ hr v) hf L (fun v _ ↦ hLr v) hLf hη

theorem oneFormSubspace_proof : oneFormSubspace :=
  oneFormSubspace_of_places rationalPlaceLaw_proof

theorem transcendental_of_mixed {x : ℝ} (hx : Irrational x) (h : mixedApproximation x) :
    Transcendental ℚ x :=
  transcendental_of_mixedApproximation hx oneFormSubspace_proof h

theorem mixedOccurrenceLaw_proof : mixedOccurrenceLaw :=
  mixedOccurrence_of_places rationalPlaceLaw_proof

theorem transcendental_of_mixedReturns (h : mixedReturns rokickiConstant) :
    Transcendental ℚ rokickiConstant :=
  mixedOccurrenceLaw_proof (mixedReturnLaw_proof _ irrational_rokickiConstant'.ne_zero h)

theorem ridoutAtTwo_proof : RidoutAtTwo :=
  ridoutAtTwo_of_places rationalPlaceLaw_proof

theorem rothFiniteness_proof : rothFiniteness :=
  rothFiniteness_of_ridout ridoutAtTwo_proof

theorem transcendental_of_roth {x : ℝ} (h : rothOccurrence x) : Transcendental ℚ x :=
  transcendental_of_rothOccurrence rothFiniteness_proof h

theorem transcendental_of_large_two_part (h : FrequentLargeTwoPart rokickiConstant) :
    Transcendental ℚ rokickiConstant :=
  transcendental_rokickiConstant_of_frequentLargeTwoPart ridoutAtTwo_proof h

theorem transcendental_of_shifted_numerator (s : ℤ)
    (h : FrequentShiftedNumerator rokickiConstant s) : Transcendental ℚ rokickiConstant :=
  transcendental_rokickiConstant_of_frequentShiftedNumerator s ridoutAtTwo_proof h

end RokickiConstant.MixedPower

#print axioms TauCeti.NumberField.exists_finset_submodule_of_approxProd_le_extension
#print axioms RokickiConstant.MixedPower.oneFormSubspace_proof
#print axioms RokickiConstant.MixedPower.transcendental_of_mixed
#print axioms RokickiConstant.MixedPower.mixedOccurrenceLaw_proof
#print axioms RokickiConstant.MixedPower.rothFiniteness_proof
#print axioms RokickiConstant.MixedPower.transcendental_of_roth
#print axioms RokickiConstant.MixedPower.transcendental_of_mixedReturns
#print axioms RokickiConstant.MixedPower.ridoutAtTwo_proof
#print axioms RokickiConstant.MixedPower.transcendental_of_large_two_part
#print axioms RokickiConstant.MixedPower.transcendental_of_shifted_numerator
