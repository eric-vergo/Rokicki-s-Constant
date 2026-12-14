/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.external.MixedLocal
import research.external.MixedHyperplane
import research.MixedPower
import research.RidoutSubspace
import research.ShiftedRidout

/-! # From the rational-place theorem to the original constant -/

open Real
namespace RokickiConstant.MixedPower
open ThirdGrid

theorem oneFormSubspace_of_places (h : rationalPlaceLaw) : oneFormSubspace :=
  oneFormSubspace_of_cover (pivotCover_of_rationalPlace h)

theorem mixedOccurrence_of_places (h : rationalPlaceLaw) : mixedOccurrenceLaw :=
  mixedPowerLaw_proof (oneFormSubspace_of_places h)

theorem ridoutAtTwo_of_places (h : rationalPlaceLaw) : RidoutAtTwo :=
  ridoutOfSubspace_proof (oneFormSubspace_of_places h)

end RokickiConstant.MixedPower

#print axioms RokickiConstant.MixedPower.oneFormSubspace_of_places
#print axioms RokickiConstant.MixedPower.mixedOccurrence_of_places
#print axioms RokickiConstant.MixedPower.ridoutAtTwo_of_places
