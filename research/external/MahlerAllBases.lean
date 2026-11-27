/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.MahlerAllBases
import research.external.PrimeDigitInputs

/-! # No all-base characteristic-zero Mahler equation for the prime series -/

namespace RokickiConstant.External

/-- One and all radix dilations of the actual prime series are linearly independent over
the rational function field, in every integer radix and over every characteristic-zero field. -/
theorem independentRokickiDilates (K : Type*) [Field K] [CharZero K] {b : ℕ} (hb : 2 ≤ b) :
    IndependentRokickiDilates K b (by omega) :=
  (shiuHypothesis (by norm_num)).independentRokickiDilates PNT.tendsto_rokickiDigit_mean K hb

end RokickiConstant.External

#print axioms RokickiConstant.External.independentRokickiDilates
