/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude (Anthropic), OpenAI Codex
-/
import research.external.Christol
import RokickiConstant.General.ReductionModP

/-! # The prime-digit power series in characteristic zero

Let `F = ∑ₙ rokickiCoeff n · Xⁿ`, so that `F(1/2) = ρ`. This file proves that the formal power
series `F` is transcendental over `K(X)` for every field `K` of characteristic zero, and over
`K[X]` for every domain `K` of characteristic zero, in particular over `ℤ[X]`. It also proves that
`F` satisfies no linear Mahler equation `∑ⱼ Pⱼ · F(X ^ (k ^ j)) = R` with rational coefficients
and rational right-hand side, for any prime power `k` and any order.

The input is the finite-field theorem
`RokickiConstant.External.transcendental_rokickiSeries_mod_prime` together with the reduction
principle of `RokickiConstant.General.ReductionModP`. These are statements about the formal
series; the arithmetic nature of the value `ρ` remains open.
-/

open PowerSeries
open scoped Polynomial RatFunc LaurentSeries

namespace RokickiConstant.External

/-- Reducing the integer series of `F` into any commutative ring gives the series of `F` there. -/
theorem map_mk_rokickiCoeff (R : Type*) [CommRing R] :
    map (Int.castRingHom R) (mk fun n ↦ (rokickiCoeff n : ℤ)) =
      mk fun n ↦ (rokickiCoeff n : R) := by
  ext n
  simp [coeff_map]

/-- The finite-field theorem, stated for the reduction of the integer series. -/
theorem transcendental_rokickiSeries_mod_prime_int (p : ℕ) [Fact p.Prime] :
    Transcendental (RatFunc (ZMod p))
      ((map (Int.castRingHom (ZMod p)) (mk fun n ↦ (rokickiCoeff n : ℤ)) : (ZMod p)⟦X⟧) :
        (ZMod p)⸨X⸩) := by
  rw [map_mk_rokickiCoeff]
  exact transcendental_rokickiSeries_mod_prime p

/-- The prime-digit series `F` is transcendental over `K(X)` for every field `K` of
characteristic zero, for example `ℚ`, `ℝ` and `ℂ`. -/
theorem transcendental_rokickiSeries (K : Type*) [Field K] [CharZero K] :
    Transcendental (RatFunc K) ((mk fun n ↦ (rokickiCoeff n : K)) : K⸨X⸩) := by
  simpa [map_mk_rokickiCoeff] using
    transcendental_ratFunc_of_zmod 2 K _ (transcendental_rokickiSeries_mod_prime_int 2)

/-- The prime-digit series `F` is transcendental over `K[X]` for every domain `K` of
characteristic zero. -/
theorem transcendental_polynomial_rokickiSeries (K : Type*) [CommRing K] [IsDomain K]
    [CharZero K] : Transcendental K[X] (mk fun n ↦ (rokickiCoeff n : K)) := by
  simpa [map_mk_rokickiCoeff] using
    transcendental_polynomial_of_zmod 2 K _ (transcendental_rokickiSeries_mod_prime_int 2)

/-- No nonzero polynomial `P(X, Y)` with integer coefficients vanishes at `Y = F`. -/
theorem aeval_rokickiSeries_ne_zero {P : ℤ[X][X]} (hP : P ≠ 0) :
    Polynomial.aeval (mk fun n ↦ (rokickiCoeff n : ℤ)) P ≠ 0 :=
  fun h ↦ hP (transcendental_iff.mp (transcendental_polynomial_rokickiSeries ℤ) P h)

/-- For every prime `p` and every field `K` of characteristic zero, the Laurent series `1` and
`F(X ^ (p ^ e))`, `e ∈ ℕ`, are linearly independent over `K(X)`. The index `none` stands for the
constant series `1`. -/
theorem linearIndependent_rokickiSeries_expand (K : Type*) [Field K] [CharZero K] (p : ℕ)
    [Fact p.Prime] :
    LinearIndependent (RatFunc K) fun o : Option ℕ ↦
      o.elim 1 fun e ↦ ((expand (p ^ e) (pow_ne_zero e (Fact.out : p.Prime).ne_zero)
        (mk fun n ↦ (rokickiCoeff n : K)) : K⟦X⟧) : K⸨X⸩) := by
  simpa [map_mk_rokickiCoeff] using
    linearIndependent_expand_of_zmod p K _ (transcendental_rokickiSeries_mod_prime_int p)

/-- **No linear Mahler relation in a prime-power base.** Let `K` be a field of characteristic
zero and `k` a prime power. If rational functions `P 0, …, P r` and `R` over `K` satisfy
`∑ⱼ P j · F(X ^ (k ^ j)) = R`, then all of them vanish. -/
theorem rokickiSeries_mahler_eq_zero (K : Type*) [Field K] [CharZero K] {k : ℕ}
    (hk : IsPrimePow k) {r : ℕ} (P : Fin (r + 1) → RatFunc K) (R : RatFunc K)
    (hrel : ∑ j, (P j : K⸨X⸩) * ((expand (k ^ (j : ℕ)) (pow_ne_zero _ hk.ne_zero)
      (mk fun n ↦ (rokickiCoeff n : K)) : K⟦X⟧) : K⸨X⸩) = R) :
    (∀ j, P j = 0) ∧ R = 0 := by
  obtain ⟨p, s, hp, hs, hpk⟩ := id hk
  subst hpk
  have : Fact p.Prime := ⟨Nat.prime_iff.mpr hp⟩
  refine eq_zero_of_mahler_of_zmod p K _ (transcendental_rokickiSeries_mod_prime_int p) hs.ne' P R
    ?_
  rw [map_mk_rokickiCoeff]
  exact hrel

/-- No polynomial relation between the two dilations can have first degree below `p ^ e`.
The degree in the second dilation is unrestricted. -/
theorem linearIndependent_rokickiSeries_mixed_powers (p : ℕ) [Fact p.Prime]
    (K : Type*) [Field K] [CharZero K] (e : ℕ) :
    LinearIndependent (RatFunc K) fun ij : Fin (p ^ e) × ℕ ↦
      (((mk fun n ↦ (rokickiCoeff n : K)) : K⸨X⸩) ^ (ij.1 : ℕ)) *
      (((expand (p ^ e) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
        (mk fun n ↦ (rokickiCoeff n : K)) : K⟦X⟧) : K⸨X⸩) ^ ij.2) := by
  simpa only [map_mk_rokickiCoeff] using
    linearIndependent_mixed_powers_of_zmod p K _ e (transcendental_rokickiSeries_mod_prime_int p)

end RokickiConstant.External

#print axioms RokickiConstant.External.transcendental_rokickiSeries
#print axioms RokickiConstant.External.transcendental_polynomial_rokickiSeries
#print axioms RokickiConstant.External.aeval_rokickiSeries_ne_zero
#print axioms RokickiConstant.External.linearIndependent_rokickiSeries_expand
#print axioms RokickiConstant.External.rokickiSeries_mahler_eq_zero
#print axioms RokickiConstant.External.linearIndependent_rokickiSeries_mixed_powers
