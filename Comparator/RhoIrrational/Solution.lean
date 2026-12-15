/-
Copyright (c) 2026 Eric Vergo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, GPT-6.3 Astra (OpenAI)
-/
module

public import Mathlib
public import RokickiConstant.Defs

import RokickiConstant.CharacterSums

/-!
# Solution: Rokicki's constant is irrational

Let `p₁ = 2 < p₂ = 3 < p₃ = 5 < ⋯` be the primes, so that `Nat.nth Nat.Prime (k + 1)` is `pₖ₊₂`.
**Rokicki's constant** is `ρ = ∑ₖ [pₖ₊₂ ≡ 3 (mod 4)] / 2 ^ (k + 1) ≈ 0.700400137965…`, the number
whose binary digits record, odd prime by odd prime, whether `p ≡ 3 (mod 4)`. Prove that `ρ` is
irrational.

The definition and goal agree with `Comparator/RhoIrrational/Challenge.lean`.
If `ρ` were rational its binary digits would be eventually
periodic (`eventuallyPeriodic_of_tsum_div_two_pow_mem_range_ratCast`), hence so would the values
`χ₄ pₖ₊₂ = 1 - 2 · [pₖ₊₂ ≡ 3 (mod 4)]` of the nontrivial Dirichlet character modulo `4`, and the
partial sums of `χ₄` over the odd primes would be `c · n + O(1)`
(`Function.EventuallyPeriodic.exists_abs_sum_sub_mul_le`). But those partial sums are neither
bounded (`RokickiConstant.not_exists_abs_sum_chi4_le`) nor linear with nonzero slope
(`RokickiConstant.not_exists_abs_sum_chi4_sub_mul_le`), by the Euler product of `L(s, χ₄)`.
The proof does not use the prime number theorem.
-/

@[expose] public section

/-- **Rokicki's constant** `ρ = ∑ₖ [pₖ₊₂ ≡ 3 (mod 4)] / 2 ^ (k + 1)`. -/
noncomputable def rho : ℝ :=
  ∑' k : ℕ, (if Nat.nth Nat.Prime (k + 1) % 4 = 3 then (1 : ℝ) else 0) / 2 ^ (k + 1)

/-- The challenge and library definitions give the same real number. -/
theorem rho_eq_rokickiConstant : rho = Real.rokickiConstant :=
  Real.primeSeries_eq_rokickiConstant

/-- Rokicki's constant is irrational. -/
theorem rho_irrational : Irrational rho := by
  rw [rho_eq_rokickiConstant]
  refine irrational_tsum_div_two_pow Real.rokickiDigit_le_one fun p hp hd ↦ ?_
  have ha : Function.EventuallyPeriodic (fun k ↦ ZMod.χ₄ (RokickiConstant.oddPrime k)) p :=
    hd.mono fun n hn ↦ by simp only [RokickiConstant.χ₄_oddPrime, hn]
  obtain ⟨c, C, hC⟩ := ha.exists_abs_sum_sub_mul_le hp
  by_cases hc : (c : ℝ) = 0
  · exact RokickiConstant.not_exists_abs_sum_chi4_le ⟨C, fun n ↦ by simpa [hc] using hC n⟩
  · exact RokickiConstant.not_exists_abs_sum_chi4_sub_mul_le ⟨c, hc, C, hC⟩

/-- The library constant is irrational by the Euler product argument. -/
theorem Real.irrational_rokickiConstant : Irrational Real.rokickiConstant :=
  rho_eq_rokickiConstant ▸ rho_irrational
