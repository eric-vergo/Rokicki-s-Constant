/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import ErdosProblems.Erdos980.GoodPrimeBridge

/-! # Mixed power tests over the tenth-eligible population -/

open Polynomial Erdos980
namespace RokickiConstant.TenthNonresidue

/-- The integral polynomial records eligibility and one positive test for each radicand. -/
noncomputable def testPolynomial (R : Type*) [CommRing R] {ι : Type*} [Fintype ι]
    (p e : ι → ℕ) : R[X] :=
  (cyclotomic 10 R * (X^10 - C 2)) * ∏ i, (X^(e i) - C (p i : R))

theorem testPolynomial_map {R S : Type*} [CommRing R] [Nontrivial R] [CommRing S]
    {ι : Type*} [Fintype ι] (p e : ι → ℕ) (φ : R →+* S) :
    (testPolynomial R p e).map φ = testPolynomial S p e := by
  simp [testPolynomial, Polynomial.map_prod, map_ofNat]

theorem testPolynomial_monic (R : Type*) [CommRing R] [Nontrivial R]
    {ι : Type*} [Fintype ι] (p e : ι → ℕ) [∀ i, NeZero (e i)] : (testPolynomial R p e).Monic :=
  ((cyclotomic.monic 10 R).mul (monic_X_pow_sub_C _ (by decide : 10 ≠ 0))).mul
    (monic_prod_of_monic _ _ (fun i _ ↦ monic_X_pow_sub_C _ (NeZero.ne (e i))))

/-- The required lower-order primitive roots are powers of a primitive tenth root. -/
theorem primitiveRoot_of_divisor_ten {M : Type*} [CommMonoid M] {z : M}
    (hz : IsPrimitiveRoot z 10) {e : ℕ} (he : e ∣ 10) :
    IsPrimitiveRoot (z^(10/e)) e := by
  have hpos : 0 < e := Nat.pos_of_dvd_of_pos he (by decide)
  have hle : e ≤ 10 := Nat.le_of_dvd (by decide) he
  have hn : 10/(10/e) = e := by interval_cases e <;> norm_num at *
  conv_rhs => rw [← hn]
  exact hz.pow_of_dvd (by interval_cases e <;> norm_num at *) (Nat.div_dvd_of_dvd he)

/-- Over primes away from two and five, splitting is exactly the positive
power tests, including the trivial exponent-one test. -/
theorem testPolynomial_splits_iff (P : ℕ) [Fact P.Prime] (hpn : ¬ P ∣ 10)
    {ι : Type*} [Fintype ι] (p e : ι → ℕ) [∀ i, NeZero (e i)] (he : ∀ i, e i ∣ 10) :
    (testPolynomial (ZMod P) p e).Splits ↔ P % 10 = 1 ∧ (∃ a : ZMod P, a^10 = 2) ∧
      ∀ i, ∃ a : ZMod P, a^(e i) = p i := by
  classical
  have hp := Fact.out (p := P.Prime)
  let f := cyclotomic 10 (ZMod P) * (X^10 - C 2)
  have hb : f = finiteFieldPatternPolynomial P 10 1 := by
    simp [f,finiteFieldPatternPolynomial,rationalPrime,Nat.nth_prime_zero_eq_two,
      show C (2 : ZMod P) = (2 : (ZMod P)[X]) from map_ofNat C 2]
  have H (hel : Eligible 10 P) :
      f.Splits ↔ ∃ a : ZMod P, a^10 = 2 := by
    obtain ⟨z,hz⟩ := GoodPrimeBridge.exists_isPrimitiveRoot_zmod_of_eligible (by decide) hel
    rw [hb,finiteFieldPatternPolynomial_splits_iff (by decide) hz]
    simp [rationalPrime,Nat.nth_prime_zero_eq_two]
  have hfac (i : ι) : (X^(e i) - C (p i : ZMod P)) ≠ 0 :=
    X_pow_sub_C_ne_zero (NeZero.pos (e i)) _
  change (f * _).Splits ↔ _
  rw [splits_mul (mul_ne_zero (cyclotomic.monic 10 _).ne_zero (X_pow_sub_C_ne_zero (by decide) _))
    (Finset.prod_ne_zero_iff.mpr (fun i _ ↦ hfac i)),splits_prod_iff (fun i _ ↦ hfac i)]
  constructor
  · rintro ⟨hf,hs⟩
    have hel := GoodPrimeBridge.eligible_of_finiteFieldPatternPolynomial_splits hp (by decide) hpn (hb ▸ (show f.Splits from hf))
    obtain ⟨z,hz⟩ := GoodPrimeBridge.exists_isPrimitiveRoot_zmod_of_eligible (by decide) hel
    exact ⟨hel.2,(H hel).mp hf,fun i ↦ (X_pow_sub_C_splits_iff_isKthPower (NeZero.pos (e i))
      (primitiveRoot_of_divisor_ten hz (he i))).mp (hs i (Finset.mem_univ i))⟩
  · rintro ⟨hmod,h2,hs⟩
    have hel : Eligible 10 P := ⟨hp,hmod⟩
    obtain ⟨z,hz⟩ := GoodPrimeBridge.exists_isPrimitiveRoot_zmod_of_eligible (by decide) hel
    exact ⟨(H hel).mpr h2,fun i _ ↦ (X_pow_sub_C_splits_iff_isKthPower (NeZero.pos (e i))
      (primitiveRoot_of_divisor_ten hz (he i))).mpr (hs i)⟩

end RokickiConstant.TenthNonresidue
