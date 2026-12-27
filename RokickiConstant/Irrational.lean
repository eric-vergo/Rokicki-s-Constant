/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, GPT-6.3 Astra (OpenAI), Claude Opus 5.6 (Anthropic)
-/
module

public import RokickiConstant.Defs

import RokickiConstant.CharacterSums

/-!
# Rokicki's constant is irrational

If `ρ` were rational its binary digits would be eventually periodic
(`RokickiConstant.eventuallyPeriodic_of_tsum_div_two_pow_mem_range_ratCast`), hence so would the
values `χ₄ pₖ₊₂ = 1 - 2 · rokickiDigit k` of the nontrivial Dirichlet character modulo `4` at the
odd primes, and the partial sums of `χ₄` over the odd primes would be `c · n + O(1)`
(`Function.EventuallyPeriodic.exists_abs_sum_sub_mul_le`). Those partial sums are not bounded
(`RokickiConstant.not_exists_abs_sum_chi4_le`), so `c ≠ 0`, and it remains to exclude linear
growth. The reduction is stated with this last step as a hypothesis, because the development
proves it twice: by the Euler product of `L(s, χ₄)`
(`RokickiConstant.not_exists_abs_sum_chi4_sub_mul_le`), which gives the theorem of this file, and
by the prime number theorem in arithmetic progressions, in the library `RokickiConstantPNT`.

## Main statements

* `RokickiConstant.irrational_rokickiConstant_of_not_linear`: `ρ` is irrational if the partial sums
  of `χ₄` over the odd primes are not `c · n + O(1)` with `c ≠ 0`.
* `Real.irrational_rokickiConstant`: `ρ` is irrational.

## Tags

Rokicki's constant, irrational, Dirichlet character
-/

public section

set_option doc.verso true
set_option doc.verso.suggestions false

open Finset

/-- **Reduction to character sums.** If the partial sums `∑_{k < n} χ₄ pₖ₊₂` are not of the form
`c · n + O(1)` with `c ≠ 0`, then Rokicki's constant is irrational. -/
theorem RokickiConstant.irrational_rokickiConstant_of_not_linear
    (h : ¬ ∃ c : ℝ, c ≠ 0 ∧ ∃ C : ℝ, ∀ n,
      |(∑ k ∈ range n, (ZMod.χ₄ (oddPrime k) : ℝ)) - c * n| ≤ C) :
    Irrational Real.rokickiConstant := by
  refine irrational_tsum_div_two_pow Real.rokickiDigit_le_one fun p hp hd ↦ ?_
  have ha : Function.EventuallyPeriodic (fun k ↦ ZMod.χ₄ (oddPrime k)) p :=
    hd.mono fun n hn ↦ by simp only [χ₄_oddPrime, hn]
  obtain ⟨c, C, hC⟩ := ha.exists_abs_sum_sub_mul_le hp
  by_cases hc : (c : ℝ) = 0
  · exact not_exists_abs_sum_chi4_le ⟨C, fun n ↦ by simpa [hc] using hC n⟩
  · exact h ⟨c, hc, C, hC⟩

/-- **Rokicki's constant is irrational**, by the Euler product of `L(s, χ₄)`. -/
theorem Real.irrational_rokickiConstant : Irrational Real.rokickiConstant :=
  RokickiConstant.irrational_rokickiConstant_of_not_linear
    RokickiConstant.not_exists_abs_sum_chi4_sub_mul_le
