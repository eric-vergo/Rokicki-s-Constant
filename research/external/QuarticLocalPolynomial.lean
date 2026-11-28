/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import ErdosProblems.Erdos980.GoodPrimeBridge

/-! # Positive quartic and quadratic tests as splitting of a single reduced polynomial -/

open Polynomial
namespace RokickiConstant.QuarticNonresidue

/-- Integral mixed polynomial, including the cyclotomic and fourth-root-of-two factors
that determine the common eligible population. -/
noncomputable def mixedPolynomial (R : Type*) [CommRing R]
    {ι κ : Type*} [Fintype ι] [Fintype κ] (p : ι → ℕ) (q : κ → ℕ) : R[X] :=
  cyclotomic 4 R * (X^4 - C 2) *
    (∏ i, (X^4 - C (p i : R))) * (∏ j, (X^2 - C (q j : R)))

theorem mixedPolynomial_map {R S : Type*} [CommRing R] [CommRing S] [Nontrivial R]
    {ι κ : Type*} [Fintype ι] [Fintype κ] (p : ι → ℕ) (q : κ → ℕ) (φ : R →+* S) :
    (mixedPolynomial R p q).map φ = mixedPolynomial S p q := by
  simp [mixedPolynomial, Polynomial.map_prod, map_ofNat]

/-- Over an odd prime field the mixed polynomial splits exactly under the required
congruence and power tests. This includes the case of empty auxiliary lists. -/
theorem mixedPolynomial_splits_iff (P : ℕ) [Fact P.Prime] (hP : P ≠ 2)
    {ι κ : Type*} [Fintype ι] [Fintype κ] (p : ι → ℕ) (q : κ → ℕ) :
    (mixedPolynomial (ZMod P) p q).Splits ↔ P % 4 = 1 ∧
      (∃ a : ZMod P, a^4 = 2) ∧ (∀ i, ∃ a : ZMod P, a^4 = p i) ∧
      (∀ j, ∃ a : ZMod P, a^2 = q j) := by
  classical
  have hp := Fact.out (p := P.Prime)
  have h4 (a : ZMod P) := X_pow_sub_C_ne_zero (by decide : 0 < 4) a
  have h2 (a : ZMod P) := X_pow_sub_C_ne_zero (by decide : 0 < 2) a
  have hcycl := (cyclotomic.monic 4 (ZMod P)).ne_zero
  have h4prod : (∏ i, (X^4 - C (p i : ZMod P))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ ↦ h4 (p i))
  have h2prod : (∏ j, (X^2 - C (q j : ZMod P))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun j _ ↦ h2 (q j))
  unfold mixedPolynomial
  rw [splits_mul (mul_ne_zero (mul_ne_zero hcycl (h4 2)) h4prod) h2prod,
    splits_mul (mul_ne_zero hcycl (h4 2)) h4prod, splits_mul hcycl (h4 2),
    splits_prod_iff (fun i _ ↦ h4 (p i)), splits_prod_iff (fun j _ ↦ h2 (q j))]
  simp only [Finset.mem_univ, forall_true_left]
  have hc : (cyclotomic 4 (ZMod P)).Splits ↔ P % 4 = 1 := by
    constructor
    · intro h
      have hne : ¬ P ∣ 4 := by
        intro e
        have := hp.dvd_of_dvd_pow (show P ∣ 2^2 from e)
        exact hP (le_antisymm (Nat.le_of_dvd (by decide) this) hp.two_le)
      have hh := Erdos980.GoodPrimeBridge.eligible_of_finiteFieldPatternPolynomial_splits
        (r := 0) hp (by decide : 0 < 4) hne (by simpa [Erdos980.finiteFieldPatternPolynomial,
          Erdos980.residuePatternPolynomial] using h)
      exact hh.2
    · intro h
      obtain ⟨z,hz⟩ := Erdos980.GoodPrimeBridge.exists_isPrimitiveRoot_zmod_of_eligible
        (by decide : 2 ≤ 4) (show Erdos980.Eligible 4 P from ⟨hp,h⟩)
      exact (X_pow_sub_one_splits hz).of_dvd (h4 1) (cyclotomic.dvd_X_pow_sub_one _ _)
  by_cases hm : P % 4 = 1
  · obtain ⟨z,hz⟩ := Erdos980.GoodPrimeBridge.exists_isPrimitiveRoot_zmod_of_eligible
      (by decide : 2 ≤ 4) (show Erdos980.Eligible 4 P from ⟨hp,hm⟩)
    have hz2 : IsPrimitiveRoot (z^2) 2 := by
      simpa using hz.pow_of_dvd (by decide : 2 ≠ 0) (by decide : 2 ∣ 4)
    simp only [hc,hm,true_and,Erdos980.X_pow_sub_C_splits_iff_isKthPower (by decide) hz,
      Erdos980.X_pow_sub_C_splits_iff_isKthPower (by decide) hz2, Erdos980.IsKthPower]
    tauto
  · simp [hc,hm]

end RokickiConstant.QuarticNonresidue
