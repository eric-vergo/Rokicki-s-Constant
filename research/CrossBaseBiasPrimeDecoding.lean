/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseBiasDecoding
import RokickiConstantPNT.DigitDensity

/-! # Unconditional finite-seed recovery for the actual prime stream -/

open Filter Real Topology Finset

namespace RokickiConstant.CrossBase

/-- Every dyadic grid point stays farther from the original value than a fixed
exponent loss eventually. This uses only the one-half mean of the prime digits. -/
theorem prime_dyadic_lower (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, ∀ a : ℤ, (1/2 : ℝ)^((1+δ)*m) < |rokickiConstant-a/2^m| := by
  have h : Tendsto (fun N : ℕ ↦ (∑ n ∈ range N, Int.fract (2^n * rokickiConstant))/N)
      atTop (𝓝 (1/2)) := by
    simp only [fract_two_pow_mul_rokickiConstant]
    exact tendsto_sum_binaryTail_rokickiDigit_div PNT.tendsto_rokickiDigit_mean
  simpa using eventually_lt_abs_sub_div_mul_two_pow (q := 1) (m := 1) h (by decide) (by decide) hδ

/-- Any fixed bias radix at least three allows seed-assisted recovery with asymptotically
one binary precision bit per decoded prime digit. -/
theorem biasPrecision_from_three {b : ℕ} (hb : 3 ≤ b) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : ℕ, ∀ N ≥ S, ∀ d : ℕ → ℕ, (∀ j, d j ≤ 1) → (∀ j < S, d j = rokickiDigit j) →
      |streamBias b d - distinctFailureBias b| ≤ (1/2 : ℝ)^((1+ε)*N) →
      ∀ j < N, d j = rokickiDigit j := by
  exact biasPrecision_from_three_of_dyadic_lower prime_dyadic_lower hb hε

/-- The precision law for the radices of the original bias problem. -/
theorem biasPrecisionLaw_proof : biasPrecisionLaw :=
  fun _ hb _ hε ↦ biasPrecision_from_three (by omega) hε

/-- Equality of bias values determines all original bits in a sufficiently small
prefix cylinder around the actual prime stream. -/
theorem biasSeedUniqueness_proof : biasSeedUniqueness :=
  biasSeedUniqueness_of_precision biasPrecisionLaw_proof

end RokickiConstant.CrossBase

#print axioms RokickiConstant.CrossBase.biasPrecisionLaw_proof
#print axioms RokickiConstant.CrossBase.biasSeedUniqueness_proof
