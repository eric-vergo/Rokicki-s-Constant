/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude (Anthropic)
-/
import RokickiConstant
import RokickiConstant.General.BitCoordinates
import RokickiConstant.General.BlockComplexity
import RokickiConstant.General.Decoding
import RokickiConstant.General.Dilation
import RokickiConstant.General.ErrorDistribution
import RokickiConstant.General.ErrorRate
import RokickiConstant.General.GeneratingSeries
import RokickiConstant.General.NaturalBoundary
import RokickiConstant.General.PrimeRuns
import RokickiConstant.General.PrimeWords
import RokickiConstant.General.Quartic
import RokickiConstant.General.WeightedResidues
import RokickiConstantPNT.CharacterSums
import RokickiConstantPNT.DigitDensity
import RokickiConstantPNT.Errors

/-! # Independent hand checks for the research modules

Importing every module above into one environment is itself the collision test: two
declarations with the same name would make the import fail. The checks below test that the
hypotheses used by conditional results are neither vacuous nor trivially true, and pin a few
concrete values against hand computation. See `research/independent-check.md`.
-/

open RokickiConstant Real Filter

/-! ## The Shiu hypothesis is not degenerate -/

/-- Shiu's hypothesis is trivially true for the modulus `1`. -/
example : ShiuHypothesis 1 := fun _ _ _ ↦ ⟨0, fun _ _ ↦ Nat.modEq_one⟩

/-- Shiu's hypothesis is false for the modulus `0`, so the `NeZero q` and `0 < q`
assumptions in the conditional theorems are needed and present. -/
example : ¬ ShiuHypothesis 0 := by
  intro h
  obtain ⟨k, hk⟩ := h 1 (by decide) 1
  have h1 : Nat.nth Nat.Prime k = 1 := by
    simpa [Nat.ModEq] using hk 0 one_pos
  exact Nat.not_prime_one (h1 ▸ Nat.prime_nth_prime k)

/-- The Shiu hypothesis for `q = 4`, `a = 3`, `L = 2` does hold: the primes `7, 11` are
consecutive and both `3 (mod 4)`. This is the content the hypothesis asks for, at a small
length. -/
example : ∃ k, ∀ i < 2, Nat.nth Nat.Prime (k + i) ≡ 3 [MOD 4] := by
  have h₃ : Nat.nth Nat.Prime 3 = 7 := Nat.nth_prime_three_eq_seven
  have h₄ : Nat.nth Nat.Prime 4 = 11 := Nat.nth_count (by decide : Nat.Prime 11)
  refine ⟨3, fun i hi ↦ ?_⟩
  interval_cases i
  · simp [h₃, Nat.ModEq]
  · simp [h₄, Nat.ModEq]

/-! ## Concrete values -/

/-- The first three digits `1, 0, 1` (primes `3, 5, 7`) give `A362583 (4) = 0b101 = 5`. -/
example : oeisA362583 3 = 5 := by
  obtain ⟨h0, h1, h2⟩ := rokickiDigit_word_101
  simp [oeisA362583, Finset.sum_range_succ, h0, h1, h2]

/-- Floor decoding at `n = 3`: `⌊8 ρ⌋ = 5`. -/
example : ⌊2 ^ 3 * rokickiConstant⌋₊ = 5 := by
  rw [nat_floor_two_pow_mul_rokickiConstant]
  obtain ⟨h0, h1, h2⟩ := rokickiDigit_word_101
  simp [oeisA362583, Finset.sum_range_succ, h0, h1, h2]

/-- The definition of analytic continuation is satisfiable on the unit circle (so
`HasNaturalBoundary` is not trivially true): `1 / (1 - z)` continues across `-1`. -/
example : ∃ F : ℂ → ℂ, ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ HasAnalyticContinuationAt F ζ :=
  ⟨_, -1, by simp, hasAnalyticContinuationAt_binarySeries_one_neg_one⟩

/-- Unconditional digit density feeding the unconditional error rates. -/
example : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, (rokickiDigit k : ℝ)) / n) atTop
    (nhds (1 / 2)) :=
  RokickiConstant.PNT.tendsto_rokickiDigit_mean

/-! ## Statements -/

#check @RokickiConstant.PNT.tendsto_classCount_mul_log_div
#check @RokickiConstant.PNT.tendsto_rokickiError_mean
#check @RokickiConstant.PNT.tendsto_rokickiError_rpow_inv
#check @RokickiConstant.PNT.eventually_lt_abs_rokickiConstant_sub_dyadic
#check @Real.exists_weightedResidueConstant_four_eq_ratCast_iff
#check @RokickiConstant.ShiuHypothesis.linearIndependent_unitClassConstant
#check @RokickiConstant.ShiuHypothesis.linearIndependent_quarticPrimeSum
#check @RokickiConstant.BoundedSpanPrimeRuns

/-! ## Axioms -/

-- Decoding and coordinates
#print axioms Real.nat_floor_two_pow_succ_mul_rokickiConstant_mod_two
#print axioms Real.round_ten_pow_mul_rokickiConstant_eq
#print axioms RokickiConstant.primeRaceLead_eq_sum
#print axioms RokickiConstant.oddPrime_succ_sub_mod_four
#print axioms RokickiConstant.oddPrime_eq_of_lt_two_pow
#print axioms RokickiConstant.primeBit_frequently_ne_one
-- PNT
#print axioms RokickiConstant.PNT.tendsto_classCount_mul_log_div
#print axioms RokickiConstant.PNT.tendsto_rokickiDigit_mean
#print axioms RokickiConstant.PNT.tendsto_rokickiError_mean
#print axioms RokickiConstant.PNT.tendsto_rokickiError_rpow_inv
#print axioms RokickiConstant.PNT.tendsto_logb_rokickiError_div
#print axioms RokickiConstant.PNT.eventually_lt_abs_rokickiConstant_sub_dyadic
-- Weighted residues and quartic
#print axioms Real.irrational_unitClassConstant
#print axioms Real.exists_weightedResidueConstant_four_eq_ratCast_iff
#print axioms RokickiConstant.shiuHypothesis_two
#print axioms RokickiConstant.ShiuHypothesis.exists_weightedResidueConstant_eq_ratCast_iff
#print axioms RokickiConstant.ShiuHypothesis.linearIndependent_unitClassConstant
#print axioms RokickiConstant.orderOf_quarticChar
#print axioms RokickiConstant.quarticChar_sq
#print axioms RokickiConstant.ShiuHypothesis.linearIndependent_quarticPrimeSum
#print axioms RokickiConstant.BoundedSpanPrimeRuns.shiuHypothesis
#print axioms RokickiConstant.ShiuHypothesis.rokickiTail_extrema
-- Generating series, complexity, words, dilation, natural boundary
#print axioms RokickiConstant.digitSeries_not_ratPolynomial_quotient
#print axioms RokickiConstant.digitSeriesCoeff_not_rational
#print axioms RokickiConstant.add_one_le_primeBlockComplexity
#print axioms RokickiConstant.frequently_rokickiDigit_transition
#print axioms RokickiConstant.rokickiDigit_word_010
#print axioms RokickiConstant.frequently_rokickiDigit_one_one
#print axioms RokickiConstant.digitSeriesCoeff_ne_polynomial_add_expand
#print axioms RokickiConstant.not_hasAnalyticContinuationAt_digitSeries_one
#print axioms RokickiConstant.not_differentiableOn_polynomial_mul_digitSeries
#print axioms RokickiConstant.hasNaturalBoundary_digitSeries_of_szego
-- Error distribution and rate
#print axioms Real.isUniformlyDistributedModOne_two_pow_mul_rokickiConstant_iff
#print axioms Real.isNormal_rokickiConstant_iff_consecutivePrimesEquidistributed
#print axioms tendsto_binaryTail_div_two_pow_rpow_inv
#print axioms eventually_one_div_two_rpow_lt_binaryTail_div_two_pow

namespace RokickiConstant.IndependentCheck

/-- The primitive of the product of the first two Rademacher functions, at rational arguments. -/
private def grayPrimitive (t : ℚ) : ℚ :=
  let s := Int.fract t
  if s ≤ 1 / 4 then s else if s ≤ 3 / 4 then 1 / 2 - s else s - 1

/-- The first four terms before the factor `-1/2` in the cumulative bias coefficient. -/
private def grayBlock (t : ℚ) : ℚ :=
  grayPrimitive t + grayPrimitive (2 * t) / 2 + grayPrimitive (4 * t) / 4 +
    grayPrimitive (8 * t) / 8

example : ∀ j : Fin 33, |grayBlock ((j.val : ℚ) / 32)| ≤ 1 / 4 := by decide +kernel

example : grayBlock (2 / 15) = 1 / 4 ∧ Int.fract (16 * (2 / 15 : ℚ)) = 2 / 15 := by
  decide +kernel

end RokickiConstant.IndependentCheck
