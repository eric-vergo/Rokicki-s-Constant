/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, GPT-6.3 Astra (OpenAI)
-/
module

public import Mathlib
public import RokickiConstant.Defs

import RokickiConstant.Irrational

/-!
# Solution: Rokicki's constant is irrational

Let `p₁ = 2 < p₂ = 3 < p₃ = 5 < ⋯` be the primes, so that `Nat.nth Nat.Prime (k + 1)` is `pₖ₊₂`.
**Rokicki's constant** is `ρ = ∑ₖ [pₖ₊₂ ≡ 3 (mod 4)] / 2 ^ (k + 1) ≈ 0.700400137965…`, the number
whose binary digits record, odd prime by odd prime, whether `p ≡ 3 (mod 4)`. We prove that `ρ` is
irrational.

The definition and goal agree with `Comparator/RhoIrrational/Challenge.lean`.
The series is the library constant `Real.rokickiConstant`, whose irrationality is
`Real.irrational_rokickiConstant` in `RokickiConstant/Irrational.lean`. The proof uses the Euler
product of `L(s, χ₄)` and not the prime number theorem.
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
  exact Real.irrational_rokickiConstant
