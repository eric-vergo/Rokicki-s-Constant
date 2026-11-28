/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PrimePowerSections
import research.external.CoordinateIndependence

/-! # The first irrational sections of every positive prime-power series -/

namespace RokickiConstant.External

/-- The exact bit-depth classification for the actual prime enumeration. -/
theorem powerSectionIrrationality : ErdosPrimeSeries.PowerSectionIrrationality :=
  ErdosPrimeSeries.powerSectionIrrationality shiuHypothesis_two_pow

#print axioms powerSectionIrrationality

end RokickiConstant.External
