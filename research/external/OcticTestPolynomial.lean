/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import ErdosProblems.Erdos980.GoodPrimeBridge

/-! # Mixed power tests over the octic-eligible population -/

open Polynomial Erdos980
namespace RokickiConstant.DyadicNonresidue

/-- The integral polynomial records eligibility and one positive test for each radicand. -/
noncomputable def testPolynomial (R : Type*) [CommRing R] {ι : Type*} [Fintype ι]
    (p e : ι → ℕ) : R[X] :=
  (cyclotomic 8 R * (X^8 - C 2)) * ∏ i, (X^(2 ^ e i) - C (p i : R))

theorem testPolynomial_map {R S : Type*} [CommRing R] [Nontrivial R] [CommRing S]
    {ι : Type*} [Fintype ι] (p e : ι → ℕ) (φ : R →+* S) :
    (testPolynomial R p e).map φ = testPolynomial S p e := by
  simp [testPolynomial, Polynomial.map_prod, map_ofNat]

theorem testPolynomial_monic (R : Type*) [CommRing R] [Nontrivial R]
    {ι : Type*} [Fintype ι] (p e : ι → ℕ) : (testPolynomial R p e).Monic :=
  ((cyclotomic.monic 8 R).mul (monic_X_pow_sub_C _ (by decide : 8 ≠ 0))).mul
    (monic_prod_of_monic _ _ (fun _ _ ↦ monic_X_pow_sub_C _ (by positivity)))

/-- The required lower-order primitive roots are all powers of an eighth root. -/
theorem primitiveRoot_dyadic_of_eighth {M : Type*} [CommMonoid M] {z : M}
    (hz : IsPrimitiveRoot z 8) {e : ℕ} (he : e ≤ 3) :
    IsPrimitiveRoot (z^(2^(3-e))) (2^e) := by
  have hd : 2^(3-e) ∣ 8 := pow_dvd_pow 2 (Nat.sub_le 3 e)
  have hh : 8 / (2 ^ (3-e)) = 2 ^ e := by interval_cases e <;> decide
  rw [← hh]
  exact hz.pow_of_dvd (by positivity) hd

/-- Over primes outside the dyadic conductor, splitting is exactly the positive
power tests, including the trivial exponent-one test. -/
theorem testPolynomial_splits_iff (P : ℕ) [Fact P.Prime] (hP : P ≠ 2)
    {ι : Type*} [Fintype ι] (p e : ι → ℕ) (he : ∀ i, e i ≤ 3) :
    (testPolynomial (ZMod P) p e).Splits ↔ P % 8 = 1 ∧ (∃ a : ZMod P, a^8 = 2) ∧
      ∀ i, ∃ a : ZMod P, a^(2 ^ e i) = p i := by
  classical
  have hp := Fact.out (p := P.Prime)
  have hpn : ¬ P ∣ 8 := fun h ↦ hP (((Nat.dvd_prime Nat.prime_two).mp
    (hp.dvd_of_dvd_pow (show P ∣ 2^3 from h))).resolve_left hp.ne_one)
  let f := cyclotomic 8 (ZMod P) * (X^8 - C 2)
  have hb : f = finiteFieldPatternPolynomial P 8 1 := by
    simp [f,finiteFieldPatternPolynomial,rationalPrime,Nat.nth_prime_zero_eq_two,
      show C (2 : ZMod P) = (2 : (ZMod P)[X]) from map_ofNat C 2]
  have H (hel : Eligible 8 P) :
      f.Splits ↔ ∃ a : ZMod P, a^8 = 2 := by
    obtain ⟨z,hz⟩ := GoodPrimeBridge.exists_isPrimitiveRoot_zmod_of_eligible (by decide) hel
    rw [hb,finiteFieldPatternPolynomial_splits_iff (by decide) hz]
    simp [rationalPrime,Nat.nth_prime_zero_eq_two]
  have hfac (i : ι) : (X^(2 ^ e i) - C (p i : ZMod P)) ≠ 0 :=
    X_pow_sub_C_ne_zero (by positivity) _
  change (f * _).Splits ↔ _
  rw [splits_mul (mul_ne_zero (cyclotomic.monic 8 _).ne_zero (X_pow_sub_C_ne_zero (by decide) _))
    (Finset.prod_ne_zero_iff.mpr (fun i _ ↦ hfac i)),splits_prod_iff (fun i _ ↦ hfac i)]
  constructor
  · rintro ⟨hf,hs⟩
    have hel := GoodPrimeBridge.eligible_of_finiteFieldPatternPolynomial_splits hp (by decide) hpn (hb ▸ (show f.Splits from hf))
    obtain ⟨z,hz⟩ := GoodPrimeBridge.exists_isPrimitiveRoot_zmod_of_eligible (by decide) hel
    exact ⟨hel.2,(H hel).mp hf,fun i ↦ (X_pow_sub_C_splits_iff_isKthPower (by positivity)
      (primitiveRoot_dyadic_of_eighth hz (he i))).mp (hs i (Finset.mem_univ i))⟩
  · rintro ⟨hmod,h2,hs⟩
    have hel : Eligible 8 P := ⟨hp,hmod⟩
    obtain ⟨z,hz⟩ := GoodPrimeBridge.exists_isPrimitiveRoot_zmod_of_eligible (by decide) hel
    exact ⟨(H hel).mpr h2,fun i _ ↦ (X_pow_sub_C_splits_iff_isKthPower (by positivity)
      (primitiveRoot_dyadic_of_eighth hz (he i))).mpr (hs i)⟩

end RokickiConstant.DyadicNonresidue
