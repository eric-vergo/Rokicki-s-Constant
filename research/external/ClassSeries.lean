/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude (Anthropic)
-/
import research.external.Shiu
import RokickiConstant.General.Automatic
import RokickiConstant.General.ClassSeries

/-! # Residue-class series of the primes over every field, unconditionally

This file is checked on Lean v4.33.0 against the public formal proof
`MaynardBFT.consecutive_primes` of the bounded-span theorem of Banks, Freiberg and
Turnage-Butterbaugh, through `RokickiConstant.External.shiuHypothesis`. It is not part of the
project's v4.36.0 build.

Let `K` be any field, of any characteristic. For a modulus `q ≥ 1`, the class series
`Fᵤ = ∑ₙ [rₙ ≡ u] X ^ (n + 1)` of the unit classes `u` modulo `q`, for the primes
`r₀ < r₁ < ⋯` coprime to `q`, are linearly independent over `K(X)`, and so are `1` and the `Fᵤ`
with `u ≠ u₀`. The same family for the sequence of all primes is linearly independent as well.
For `q = 4` the series `F(X) = ∑ₖ bₖ X ^ (k + 1)` of the binary digits of Rokicki's constant is
not a rational function over any field. These are statements about formal series; they do not
concern the values at `X = 1 / 2`.

## Main statements

* `RokickiConstant.External.linearIndependent_classSeries_ratFunc`: the unit-class series of the
  primes coprime to `q` are linearly independent over `K(X)`.
* `RokickiConstant.External.linearIndependent_option_classSeries_ratFunc`: `1` and all of them
  but one are linearly independent over `K(X)`.
* `RokickiConstant.External.linearIndependent_classSeries_nthPrime_ratFunc`: the unit-class series
  of the sequence of all primes `2, 3, 5, …` are linearly independent over `K(X)`.
* `RokickiConstant.External.linearIndependent_one_rokickiSeries`: `1` and
  `F = ∑ₙ rokickiCoeff n · Xⁿ` are linearly independent over `K(X)`.
* `RokickiConstant.External.polynomial_mul_rokickiSeries_ne`: `Q F` is not a polynomial for any
  nonzero polynomial `Q` over `K`.
-/

open PowerSeries
open scoped Polynomial RatFunc LaurentSeries

namespace RokickiConstant.External

variable (K : Type*) [Field K]

/-- The unit-class series modulo `q` of the primes coprime to `q` are linearly independent over
`K(X)`, for every field `K`. -/
theorem linearIndependent_classSeries_ratFunc {q : ℕ} [NeZero q] :
    LinearIndependent (RatFunc K) fun u ↦ (classSeries K (coprimePrimeUnit q) u : K⸨X⸩) :=
  (shiuHypothesis (Nat.pos_of_neZero q)).linearIndependent_classSeries_ratFunc

/-- Omitting any one unit `u₀`, `1` and the unit-class series modulo `q` of the primes coprime to
`q` are linearly independent over `K(X)`, for every field `K`. -/
theorem linearIndependent_option_classSeries_ratFunc {q : ℕ} [NeZero q] (u₀ : (ZMod q)ˣ) :
    LinearIndependent (RatFunc K) fun i : Option {u // u ≠ u₀} ↦
      i.elim 1 fun u ↦ (classSeries K (coprimePrimeUnit q) u.val : K⸨X⸩) :=
  (shiuHypothesis (Nat.pos_of_neZero q)).linearIndependent_option_classSeries_ratFunc u₀

/-- The unit-class series modulo `q` of the sequence of all primes `p₀ = 2, p₁ = 3, …` are
linearly independent over `K(X)`, for every field `K`. -/
theorem linearIndependent_classSeries_nthPrime_ratFunc {q : ℕ} [NeZero q] :
    LinearIndependent (RatFunc K) fun u : (ZMod q)ˣ ↦
      (classSeries K (fun n ↦ (Nat.nth Nat.Prime n : ZMod q)) (u : ZMod q) : K⸨X⸩) :=
  (shiuHypothesis (Nat.pos_of_neZero q)).linearIndependent_classSeries_nthPrime_ratFunc

/-- The digit series `F = ∑ₙ rokickiCoeff n · Xⁿ` of Rokicki's constant is the class series of
`3` modulo `4` among the odd primes. -/
theorem mk_rokickiCoeff_eq_classSeries :
    (mk fun n ↦ (rokickiCoeff n : K)) = classSeries K (coprimePrimeUnit 4) (-1) := by
  ext (_ | k)
  · simp [rokickiCoeff]
  · rw [coeff_succ_classSeries_coprimePrimeUnit_four, coeff_mk, rokickiCoeff]

/-- **The digit series of Rokicki's constant is not rational over any field**: `1` and
`F = ∑ₙ rokickiCoeff n · Xⁿ` are linearly independent over `K(X)`, for every field `K`. -/
theorem linearIndependent_one_rokickiSeries :
    LinearIndependent (RatFunc K) ![1, ((mk fun n ↦ (rokickiCoeff n : K)) : K⸨X⸩)] := by
  rw [mk_rokickiCoeff_eq_classSeries]
  exact (shiuHypothesis (by norm_num)).linearIndependent_one_classSeries_four_ratFunc

/-- For every field `K` and every nonzero polynomial `Q` over `K`, the product of `Q` and the digit
series `F = ∑ₙ rokickiCoeff n · Xⁿ` is not a polynomial. -/
theorem polynomial_mul_rokickiSeries_ne {P Q : K[X]} (hQ : Q ≠ 0) :
    (Q : K⟦X⟧) * (mk fun n ↦ (rokickiCoeff n : K)) ≠ P := by
  rw [mk_rokickiCoeff_eq_classSeries]
  exact (shiuHypothesis (by norm_num)).polynomial_mul_classSeries_four_ne hQ

end RokickiConstant.External

#print axioms RokickiConstant.External.linearIndependent_classSeries_ratFunc
#print axioms RokickiConstant.External.linearIndependent_option_classSeries_ratFunc
#print axioms RokickiConstant.External.linearIndependent_classSeries_nthPrime_ratFunc
#print axioms RokickiConstant.External.mk_rokickiCoeff_eq_classSeries
#print axioms RokickiConstant.External.linearIndependent_one_rokickiSeries
#print axioms RokickiConstant.External.polynomial_mul_rokickiSeries_ne
