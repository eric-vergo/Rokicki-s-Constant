/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseBiasDecoding
import RokickiConstantPNT.DigitDensity

/-! # Unconditional finite-seed recovery for the actual prime stream -/

open Filter Real Topology Finset

namespace RokickiConstant.CrossBase

/-- Any fixed bias radix at least four allows seed-assisted recovery with asymptotically
one binary precision bit per decoded prime digit. -/
theorem biasPrecisionLaw_proof : biasPrecisionLaw := by
  apply biasPrecisionLaw_of_dyadic_lower
  intro δ hδ
  have h : Tendsto (fun N : ℕ ↦ (∑ n ∈ range N, Int.fract (2^n * rokickiConstant))/N)
      atTop (𝓝 (1/2)) := by
    simp only [fract_two_pow_mul_rokickiConstant]
    exact tendsto_sum_binaryTail_rokickiDigit_div PNT.tendsto_rokickiDigit_mean
  simpa using eventually_lt_abs_sub_div_mul_two_pow (q := 1) (m := 1) h (by decide) (by decide) hδ

/-- Equality of bias values determines all original bits in a sufficiently small
prefix cylinder around the actual prime stream. -/
theorem biasSeedUniqueness_proof : biasSeedUniqueness :=
  biasSeedUniqueness_of_precision biasPrecisionLaw_proof

end RokickiConstant.CrossBase

#print axioms RokickiConstant.CrossBase.biasPrecisionLaw_proof
#print axioms RokickiConstant.CrossBase.biasSeedUniqueness_proof
