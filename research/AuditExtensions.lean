/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import RokickiConstant
import RokickiConstantPNT.Errors
import Lean.Util.CollectAxioms

/-! # Axiom checks for research results on Lean 4.36 -/

open Lean in
/-- Print the axiom dependencies and fail the check on any unapproved axiom. -/
elab "#audit_research " id:ident : command => do
  let decl ← Elab.Command.liftCoreM <| Elab.realizeGlobalConstNoOverloadWithInfo id
  let deps ← collectAxioms decl
  let extra := deps.filter fun a ↦ !(#[``propext, ``Classical.choice, ``Quot.sound].contains a)
  unless extra.isEmpty do throwErrorAt id "{decl} uses {extra}"
  logInfoAt id m!"{decl}: {deps}"

#audit_research Real.nat_floor_two_pow_succ_mul_rokickiConstant_mod_two
#audit_research Real.rokickiConstant_sub_oeisA362583_div_mem_Ioo
#audit_research Real.two_pow_mul_rokickiConstant_sub_oeisA362583
#audit_research Real.fract_two_pow_mul_rokickiConstant
#audit_research Int.forall_floor_eq_floor_of_mem_Ioo_iff
#audit_research forall_round_eq_round_of_mem_Ioo_iff
#audit_research RokickiConstant.primeRaceLead_eq_sum
#audit_research RokickiConstant.oddPrime_succ_sub_mod_four
#audit_research Real.primeBitCoordinate_zero
#audit_research Real.primeBitCoordinate_one
#audit_research Real.nat_floor_two_pow_succ_mul_primeBitCoordinate_mod_two
#audit_research RokickiConstant.oddPrime_mod_two_pow_eq
#audit_research RokickiConstant.oddPrime_eq_of_lt_two_pow
#audit_research RokickiConstant.PNT.tendsto_classCount_mul_log_div
#audit_research RokickiConstant.PNT.tendsto_rokickiDigit_mean
#audit_research RokickiConstant.PNT.tendsto_rokickiError_mean
#audit_research RokickiConstant.PNT.tendsto_rokickiError_rpow_inv
#audit_research RokickiConstant.PNT.tendsto_logb_rokickiError_div
#audit_research RokickiConstant.PNT.eventually_lt_abs_rokickiConstant_sub_dyadic
#audit_research Real.isUniformlyDistributedModOne_binaryTail_rokickiDigit_iff_isNormal
#audit_research Real.isNormal_rokickiConstant_iff_consecutivePrimesEquidistributed
#audit_research irrational_tsum_div_pow_of_zero_runs
#audit_research Real.irrational_unitClassConstant
#audit_research Real.exists_weightedResidueConstant_four_eq_ratCast_iff
#audit_research Real.unitClassConstant_four_three_two
#audit_research RokickiConstant.ShiuHypothesis.exists_weightedResidueConstant_eq_ratCast_iff
#audit_research RokickiConstant.ShiuHypothesis.ratCast_add_sum_mul_unitClassConstant_eq_zero_iff
#audit_research RokickiConstant.ShiuHypothesis.character_encoding_rational_iff
#audit_research RokickiConstant.orderOf_quarticChar
#audit_research RokickiConstant.ShiuHypothesis.linearIndependent_quarticPrimeSum
#audit_research RokickiConstant.BoundedSpanPrimeRuns.shiuHypothesis
#audit_research RokickiConstant.ShiuHypothesis.rokickiTail_extrema
#audit_research RokickiConstant.ShiuHypothesis.rokicki_run_boundaries
#audit_research RokickiConstant.frequently_rokickiDigit_one_one
#audit_research RokickiConstant.frequently_rokickiDigit_transition
#audit_research RokickiConstant.rokickiDigit_word_010
#audit_research RokickiConstant.rokickiDigit_word_101
#audit_research RokickiConstant.add_one_le_primeBlockComplexity
#audit_research RokickiConstant.summable_digitSeries_iff
#audit_research RokickiConstant.digitSeries_inv_natCast
#audit_research RokickiConstant.digitSeriesCoeff_not_rational
#audit_research RokickiConstant.digitSeries_not_complexPolynomial_quotient
#audit_research RokickiConstant.digitSeriesCoeff_ne_polynomial_add_expand
#audit_research RokickiConstant.not_hasAnalyticContinuationAt_digitSeries_one
#audit_research RokickiConstant.hasNaturalBoundary_digitSeries_of_szego
#audit_research RokickiConstant.digitSeries_mahler_eq_zero
