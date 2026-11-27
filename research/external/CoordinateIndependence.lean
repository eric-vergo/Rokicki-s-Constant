/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude (Anthropic)
-/
import research.external.Shiu
import RokickiConstant.General.CoordinateIndependence

/-! # Independence of the prime-bit coordinates, unconditionally

This file is checked on Lean v4.33.0 against the public formal proof
`MaynardBFT.consecutive_primes` of the bounded-span theorem of Banks, Freiberg and
Turnage-Butterbaugh, through `RokickiConstant.External.shiuHypothesis`. It is not part of the
project's v4.36.0 build.

The prime-bit coordinate `ρⱼ` (`Real.primeBitCoordinate j`) is the number whose `k`-th binary
digit is the bit of weight `2 ^ j` of the `k`-th odd prime. Its first two members are `ρ₀ = 1` and
`ρ₁ = ρ`, Rokicki's original constant built from the primes `p ≡ 3 (mod 4)`.

## Main statements

* `RokickiConstant.External.linearIndependent_primeBitCoordinate`: the countable family
  `ρ₀ = 1, ρ₁ = ρ, ρ₂, …` is linearly independent over `ℚ`.
* `RokickiConstant.External.irrational_primeBitCoordinate`: every `ρⱼ` with `j ≥ 1` is
  irrational.
* `RokickiConstant.External.rokickiConstant_notMem_span`: `ρ` is not a rational combination of
  `1` and the coordinates `ρⱼ`, `j ≥ 2`.
* `RokickiConstant.External.ncard_setOf_primeBitCoordinate_mem_intermediateField_le`,
  `RokickiConstant.External.ncard_setOf_primeBitCoordinate_mem_range_le`: a real subfield of
  degree `d` over `ℚ`, for instance the image of a real embedding of a number field of degree
  `d`, contains at most `d - 1` coordinates `ρⱼ` with `j ≥ 1`.
* `RokickiConstant.External.transcendental_rokickiConstant_of_infinite`: if infinitely many
  coordinates `ρⱼ` lie in `ℚ(ρ)`, then `ρ` is transcendental.
* `RokickiConstant.External.linearIndependent_primeBitMonomial`: the bit-product constants `ρ_S`
  over the finite sets `S` of positive bit positions are linearly independent over `ℚ`.
-/

open IntermediateField Module

namespace RokickiConstant.External

/-- Shiu's theorem modulo every power of two `2 ^ k` with `k ≥ 2`. -/
theorem shiuHypothesis_two_pow (k : ℕ) (_ : 2 ≤ k) : ShiuHypothesis (2 ^ k) :=
  shiuHypothesis (by positivity)

/-- **Linear independence of the prime-bit coordinates**: the countable family
`ρ₀ = 1, ρ₁ = ρ, ρ₂, ρ₃, …` is linearly independent over `ℚ`. -/
theorem linearIndependent_primeBitCoordinate :
    LinearIndependent ℚ Real.primeBitCoordinate :=
  Real.linearIndependent_primeBitCoordinate shiuHypothesis_two_pow

/-- Every prime-bit coordinate `ρⱼ` with `j ≥ 1` is irrational. -/
theorem irrational_primeBitCoordinate {j : ℕ} (hj : 1 ≤ j) :
    Irrational (Real.primeBitCoordinate j) :=
  Real.irrational_primeBitCoordinate hj (shiuHypothesis (by positivity))

/-- Rokicki's constant `ρ = ρ₁` is not a rational combination of `1` and the higher coordinates
`ρⱼ`, `j ≥ 2`. -/
theorem rokickiConstant_notMem_span :
    Real.rokickiConstant ∉
      Submodule.span ℚ (insert 1 (Real.primeBitCoordinate '' Set.Ici 2)) :=
  Real.rokickiConstant_notMem_span shiuHypothesis_two_pow

/-- A finite-degree real subfield contains coordinates from only finitely many bit positions. -/
theorem finite_setOf_primeBitCoordinate_mem_intermediateField (K : IntermediateField ℚ ℝ)
    [FiniteDimensional ℚ K] : {j | Real.primeBitCoordinate j ∈ K}.Finite :=
  Real.finite_setOf_primeBitCoordinate_mem_intermediateField shiuHypothesis_two_pow K

/-- **Degree bound**: a real subfield `K` of degree `d` over `ℚ` contains at most `d - 1`
coordinates `ρⱼ` with `j ≥ 1`. -/
theorem ncard_setOf_primeBitCoordinate_mem_intermediateField_le (K : IntermediateField ℚ ℝ)
    [FiniteDimensional ℚ K] :
    {j | 1 ≤ j ∧ Real.primeBitCoordinate j ∈ K}.ncard ≤ finrank ℚ K - 1 :=
  Real.ncard_setOf_primeBitCoordinate_mem_intermediateField_le shiuHypothesis_two_pow K

/-- **Degree bound for number fields**: the image of a real embedding `σ` of a number field `K` of
degree `d` contains at most `d - 1` coordinates `ρⱼ` with `j ≥ 1`. -/
theorem ncard_setOf_primeBitCoordinate_mem_range_le {K : Type*} [Field K] [NumberField K]
    (σ : K →+* ℝ) :
    {j | 1 ≤ j ∧ Real.primeBitCoordinate j ∈ Set.range σ}.ncard ≤ finrank ℚ K - 1 :=
  Real.ncard_setOf_primeBitCoordinate_mem_range_le shiuHypothesis_two_pow σ

/-- If infinitely many coordinates `ρⱼ` are rational polynomials `P(x)` in a real number `x`, then
`x` is transcendental. -/
theorem transcendental_of_infinite_setOf_exists_aeval_eq_primeBitCoordinate {x : ℝ}
    (hx : {j | ∃ P : Polynomial ℚ, Polynomial.aeval x P = Real.primeBitCoordinate j}.Infinite) :
    Transcendental ℚ x :=
  Real.transcendental_of_infinite_setOf_exists_aeval_eq_primeBitCoordinate
    shiuHypothesis_two_pow hx

/-- **A criterion for the transcendence of Rokicki's constant**: if infinitely many coordinates
`ρⱼ` lie in `ℚ(ρ)`, then `ρ` is transcendental. -/
theorem transcendental_rokickiConstant_of_infinite
    (hx : {j | Real.primeBitCoordinate j ∈ ℚ⟮Real.rokickiConstant⟯}.Infinite) :
    Transcendental ℚ Real.rokickiConstant :=
  Real.transcendental_rokickiConstant_of_infinite shiuHypothesis_two_pow hx

/-- **Linear independence of the bit-product constants**: the constants `ρ_S`, whose `k`-th binary
digit is the product over `j ∈ S` of the bits of weight `2 ^ j` of the `k`-th odd prime, over the
finite sets `S` of positive bit positions, are linearly independent over `ℚ`. They include
`ρ_∅ = 1` and `ρ_{j} = ρⱼ`. -/
theorem linearIndependent_primeBitMonomial :
    LinearIndependent ℚ fun S : {S : Finset ℕ // 0 ∉ S} ↦ Real.primeBitMonomial S :=
  Real.linearIndependent_primeBitMonomial shiuHypothesis_two_pow

#print axioms linearIndependent_primeBitMonomial
#print axioms shiuHypothesis_two_pow
#print axioms linearIndependent_primeBitCoordinate
#print axioms irrational_primeBitCoordinate
#print axioms rokickiConstant_notMem_span
#print axioms finite_setOf_primeBitCoordinate_mem_intermediateField
#print axioms ncard_setOf_primeBitCoordinate_mem_intermediateField_le
#print axioms ncard_setOf_primeBitCoordinate_mem_range_le
#print axioms transcendental_of_infinite_setOf_exists_aeval_eq_primeBitCoordinate
#print axioms transcendental_rokickiConstant_of_infinite

end RokickiConstant.External
