/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.DigitPeakSigned
import research.DigitPeakSequence
import research.external.DigitModeLower
import RokickiConstantPNT.DigitDensity

/-! # Angular maxima of the prime series -/

namespace RokickiConstant

theorem signedPeakLaw_proof : signedPeakLaw :=
  Peak.signed_of_mode PNT.tendsto_rokickiDigit_mean (digitModeLowerLaw_proof 1 zero_lt_one)

theorem rawPeakLaw_proof : rawPeakLaw :=
  Peak.raw_of_signed PNT.tendsto_rokickiDigit_mean signedPeakLaw_proof

theorem peakSequenceLaw_proof : peakSequenceLaw :=
  Peak.sequence_of_raw PNT.tendsto_rokickiDigit_mean rawPeakLaw_proof

end RokickiConstant

#print axioms RokickiConstant.signedPeakLaw_proof
#print axioms RokickiConstant.rawPeakLaw_proof
#print axioms RokickiConstant.peakSequenceLaw_proof
