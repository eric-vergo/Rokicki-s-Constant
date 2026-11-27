/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude (Anthropic)
-/
import research.ReplacementSectionFamily
import research.external.CoordinateIndependence

/-! # Independent finite-bit sections, unconditionally

This file is checked on Lean v4.33.0 against the public formal proof
`MaynardBFT.consecutive_primes` of the bounded-span theorem, through
`RokickiConstant.External.shiuHypothesis_two_pow`. It is not part of the project's v4.36.0
build.

## Main statements

* `RokickiConstant.External.linearIndependent_erdos_bitSection`: the number `1` and the sections
  `S₂, S₃, …` of the Erdős prime series are linearly independent over `ℚ`.
* `RokickiConstant.External.eq_zero_of_add_sum_mul_erdos_bitSection_eq_zero`: the same statement as
  a vanishing rational relation.
* `RokickiConstant.External.exists_rational_limit_independent_sections`: for every prefix length
  `N + 1` and every diverging displacement allowance there is one sequence, agreeing with the
  primes modulo four everywhere and eventually modulo every fixed modulus, whose weighted sum is
  rational and whose sections from two bits on are jointly independent with `1` over `ℚ`.
-/

namespace RokickiConstant.External

/-- **Independence of the sections**: `1, S₂, S₃, …` are linearly independent over `ℚ`. -/
theorem linearIndependent_erdos_bitSection :
    LinearIndependent ℚ fun o : Option ℕ ↦
      o.elim 1 fun k ↦ ErdosPrimeSeries.bitSection (k + 2) :=
  ErdosPrimeSeries.linearIndependent_bitSection shiuHypothesis_two_pow

/-- **No rational relation among the sections**: if `a + ∑ₖ cₖ Sₖ₊₂ = 0` with rational `a` and
`cₖ`, then `a` and every `cₖ` vanish. -/
theorem eq_zero_of_add_sum_mul_erdos_bitSection_eq_zero {s : Finset ℕ} {a : ℚ} {c : ℕ → ℚ}
    (hs : (a : ℝ) + ∑ k ∈ s, (c k : ℝ) * ErdosPrimeSeries.bitSection (k + 2) = 0) :
    a = 0 ∧ ∀ k ∈ s, c k = 0 :=
  ErdosPrimeSeries.eq_zero_of_add_sum_mul_bitSection_eq_zero shiuHypothesis_two_pow hs

/-- **A rational sum with independent sections.** Every diverging displacement allowance permits a
single sequence with rational weighted sum whose sections from two bits on are jointly linearly
independent with `1` over `ℚ`. -/
theorem exists_rational_limit_independent_sections :
    ErdosResidueTargets.rationalLimitIndependentSections :=
  ErdosResidueTargets.rationalLimitIndependentSections_of_primeSections
    linearIndependent_erdos_bitSection

#print axioms linearIndependent_erdos_bitSection
#print axioms eq_zero_of_add_sum_mul_erdos_bitSection_eq_zero
#print axioms exists_rational_limit_independent_sections
#print axioms ErdosResidueTargets.intervalNearPrimeSum_proof
#print axioms ErdosResidueTargets.sub_replacementSection_eq
#print axioms ErdosResidueTargets.tendsto_sub_replacementSection_div

end RokickiConstant.External
