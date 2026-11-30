/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import ErdosProblems.Erdos980.GoodPrimeBridge

/-! # Mixed power tests over the dyadic-eligible population -/

open Polynomial Erdos980
namespace RokickiConstant.DyadicNonresidue

variable (k : ℕ)
local notation "radix" => (2^k : ℕ)

/-- The integral polynomial records eligibility and one positive test for each radicand. -/
noncomputable def dyadicTestPolynomial (R : Type*) [CommRing R] {ι : Type*} [Fintype ι]
    (p e : ι → ℕ) : R[X] :=
  (cyclotomic radix R * (X^radix - C 2)) * ∏ i, (X^(2 ^ e i) - C (p i : R))

theorem dyadicTestPolynomial_map {R S : Type*} [CommRing R] [Nontrivial R] [CommRing S]
    {ι : Type*} [Fintype ι] (p e : ι → ℕ) (φ : R →+* S) :
    (dyadicTestPolynomial k R p e).map φ = dyadicTestPolynomial k S p e := by
  simp [dyadicTestPolynomial, Polynomial.map_prod, map_ofNat]

theorem dyadicTestPolynomial_monic (R : Type*) [CommRing R] [Nontrivial R]
    {ι : Type*} [Fintype ι] (p e : ι → ℕ) : (dyadicTestPolynomial k R p e).Monic :=
  ((cyclotomic.monic radix R).mul (monic_X_pow_sub_C _ (by positivity : radix ≠ 0))).mul
    (monic_prod_of_monic _ _ (fun _ _ ↦ monic_X_pow_sub_C _ (by positivity)))

/-- The required lower-order primitive roots are all powers of the primitive root of the full radix. -/
theorem primitiveRoot_dyadic_of_dyadic {M : Type*} [CommMonoid M] {z : M}
    (hz : IsPrimitiveRoot z radix) {e : ℕ} (he : e ≤ k) :
    IsPrimitiveRoot (z^(2^(k-e))) (2^e) := by
  have hd : 2^(k-e) ∣ radix := pow_dvd_pow 2 (Nat.sub_le k e)
  have hh : radix / (2 ^ (k-e)) = 2 ^ e := by
    rw [show radix = 2^e * 2^(k-e) by rw [← pow_add, Nat.add_sub_of_le he]]
    exact Nat.mul_div_cancel _ (by positivity)
  rw [← hh]
  exact hz.pow_of_dvd (by positivity) hd

/-- Over primes outside the dyadic conductor, splitting is exactly the positive
power tests, including the trivial exponent-one test. -/
theorem dyadicTestPolynomial_splits_iff (hk : 1 ≤ k) (P : ℕ) [Fact P.Prime] (hP : P ≠ 2)
    {ι : Type*} [Fintype ι] (p e : ι → ℕ) (he : ∀ i, e i ≤ k) :
    (dyadicTestPolynomial k (ZMod P) p e).Splits ↔ P % radix = 1 ∧ (∃ a : ZMod P, a^radix = 2) ∧
      ∀ i, ∃ a : ZMod P, a^(2 ^ e i) = p i := by
  classical
  have hrad : 2 ≤ radix := show 2^1 ≤ 2^k from Nat.pow_le_pow_right (by decide) hk
  have hmod1 : 1 % radix = 1 := Nat.mod_eq_of_lt hrad
  have hp := Fact.out (p := P.Prime)
  have hpn : ¬ P ∣ radix := fun h ↦ hP (((Nat.dvd_prime Nat.prime_two).mp
    (hp.dvd_of_dvd_pow (show P ∣ 2^k from h))).resolve_left hp.ne_one)
  let f := cyclotomic radix (ZMod P) * (X^radix - C 2)
  have hb : f = finiteFieldPatternPolynomial P radix 1 := by
    simp [f,finiteFieldPatternPolynomial,rationalPrime,Nat.nth_prime_zero_eq_two,
      show C (2 : ZMod P) = (2 : (ZMod P)[X]) from map_ofNat C 2]
  have H (hel : Eligible radix P) :
      f.Splits ↔ ∃ a : ZMod P, a^radix = 2 := by
    obtain ⟨z,hz⟩ := GoodPrimeBridge.exists_isPrimitiveRoot_zmod_of_eligible hrad hel
    rw [hb,finiteFieldPatternPolynomial_splits_iff (by positivity) hz]
    simp [rationalPrime,Nat.nth_prime_zero_eq_two]
  have hfac (i : ι) : (X^(2 ^ e i) - C (p i : ZMod P)) ≠ 0 :=
    X_pow_sub_C_ne_zero (by positivity) _
  change (f * _).Splits ↔ _
  rw [splits_mul (mul_ne_zero (cyclotomic.monic radix _).ne_zero (X_pow_sub_C_ne_zero (by positivity) _))
    (Finset.prod_ne_zero_iff.mpr (fun i _ ↦ hfac i)),splits_prod_iff (fun i _ ↦ hfac i)]
  constructor
  · rintro ⟨hf,hs⟩
    have hel := GoodPrimeBridge.eligible_of_finiteFieldPatternPolynomial_splits hp (by positivity) hpn (hb ▸ (show f.Splits from hf))
    obtain ⟨z,hz⟩ := GoodPrimeBridge.exists_isPrimitiveRoot_zmod_of_eligible hrad hel
    exact ⟨by simpa [Nat.ModEq,hmod1] using hel.2,(H hel).mp hf,fun i ↦ (X_pow_sub_C_splits_iff_isKthPower (by positivity)
      (primitiveRoot_dyadic_of_dyadic k hz (he i))).mp (hs i (Finset.mem_univ i))⟩
  · rintro ⟨hmod,h2,hs⟩
    have hel : Eligible radix P := ⟨hp,by simpa [Nat.ModEq,hmod1] using hmod⟩
    obtain ⟨z,hz⟩ := GoodPrimeBridge.exists_isPrimitiveRoot_zmod_of_eligible hrad hel
    exact ⟨(H hel).mpr h2,fun i _ ↦ (X_pow_sub_C_splits_iff_isKthPower (by positivity)
      (primitiveRoot_dyadic_of_dyadic k hz (he i))).mpr (hs i)⟩

end RokickiConstant.DyadicNonresidue
