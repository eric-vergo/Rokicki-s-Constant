/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.MahlerBecker
import research.external.PrimeDigitInputs

/-!
# Infinite rational kernel rank for the coefficients of the prime series
-/

namespace RokickiConstant.External

/-- For every radix at least two, the rational span of all arithmetic subsequences of
the prime coefficients along radix powers has infinite dimension. -/
theorem infiniteRokickiKernelRank {b : ℕ} (hb : 2 ≤ b) : InfiniteRokickiKernelRank b :=
  (shiuHypothesis (by norm_num)).not_fg_radixKernel_rokickiCoeff ℚ PNT.tendsto_rokickiDigit_mean hb

/-- The prime series satisfies no normalized polynomial Mahler recurrence in any integer
radix. This holds over every field, including fields of positive characteristic. -/
theorem not_hasNormalizedMahlerEquation (K : Type) [Field K] {b : ℕ} (hb : 2 ≤ b) :
    ¬ HasNormalizedMahlerEquation K b (by omega)
      (PowerSeries.mk fun n ↦ (rokickiCoeff n : K)) := by
  intro h
  apply (shiuHypothesis (by norm_num)).not_fg_radixKernel_rokickiCoeff K
    PNT.tendsto_rokickiDigit_mean hb
  simpa only [PowerSeries.coeff_mk] using h.fg_radixKernel hb

/-- The normalized obstruction also allows any polynomial forcing term on the right. -/
theorem not_hasAffineMahlerEquation (K : Type) [Field K] {b : ℕ} (hb : 2 ≤ b) :
    ¬ HasAffineMahlerEquation K b (by omega)
      (PowerSeries.mk fun n ↦ (rokickiCoeff n : K)) := by
  intro h
  apply (shiuHypothesis (by norm_num)).not_fg_radixKernel_rokickiCoeff K
    PNT.tendsto_rokickiDigit_mean hb
  simpa only [PowerSeries.coeff_mk] using h.fg_radixKernel hb

end RokickiConstant.External

#print axioms RokickiConstant.External.infiniteRokickiKernelRank

#print axioms RokickiConstant.External.not_hasNormalizedMahlerEquation

#print axioms RokickiConstant.External.not_hasAffineMahlerEquation
