/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import BoundedGaps.PrimeNumberTheorem.Analytic.PrimeCounting
import research.external.SexticEligibleDegree
import research.external.OcticEligibility
import research.external.SexticLeastValuesTargets
import research.external.QuarticPolynomialDensity
import research.DyadicSplittingTargets

/-! # Natural density of the sextic-eligible primes -/

open Polynomial IntermediateField Erdos980 Filter
open scoped Topology
namespace RokickiConstant.SexticNonresidue

local notation "K₆" => CyclotomicField 6 ℚ

private theorem kummer_one_eq :
    kummerFieldPolynomial 6 1 = cyclotomic 6 ℚ * (X ^ 6 - C 2) := by
  simp [kummerFieldPolynomial, rationalPrime, Nat.nth_prime_zero_eq_two,
    show C (2 : ℚ) = (2 : ℚ[X]) from map_ofNat C 2]

private theorem splits_in (F : Type*) [Field F] [CharZero F] (z b : F)
    (hz : IsPrimitiveRoot z 6) (hb : b^6 = 2) :
    ((kummerFieldPolynomial 6 1).map (algebraMap ℚ F)).Splits := by
  rw [kummer_one_eq, Polynomial.map_mul, map_cyclotomic, Polynomial.map_sub,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, map_ofNat]
  have hc : (cyclotomic 6 F).Splits := (X_pow_sub_one_splits hz).of_dvd
    (X_pow_sub_C_ne_zero (by decide : 0 < 6) (1 : F)) (cyclotomic.dvd_X_pow_sub_one 6 F)
  exact hc.mul (X_pow_sub_C_splits_of_isPrimitiveRoot hz hb)

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Canonical splitting-field version of the sextic eligibility degree. -/
theorem sextic_kummerDegree_one : kummerDegree 6 1 = 12 := by
  classical
  let : Algebra ℚ K₆ := CyclotomicField.algebra 6 ℚ
  let Ω := AlgebraicClosure K₆
  let : Algebra ℚ Ω := DivisionRing.toRatAlgebra
  let : IsScalarTower ℚ K₆ Ω := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (2 : Ω) (by decide : 0 < 6)
  let L := adjoin K₆ {a}
  let f := kummerFieldPolynomial 6 1
  have hmon : f.Monic := by
    dsimp [f]; rw [kummer_one_eq]
    exact (cyclotomic.monic _ _).mul (monic_X_pow_sub_C _ (by decide))
  have hz := IsCyclotomicExtension.zeta_spec 6 ℚ K₆
  let α : L := ⟨a, subset_adjoin _ _ (Set.mem_singleton _)⟩
  have haL : α ^ 6 = 2 := Subtype.ext ha
  have hzL := hz.map_of_injective (algebraMap K₆ L).injective
  have spl : (f.map (algebraMap ℚ L)).Splits := splits_in L _ α hzL haL
  let M := adjoin ℚ (f.rootSet Ω)
  have base_mem (x : K₆) : algebraMap K₆ Ω x ∈ M := by
    let emb := IsScalarTower.toAlgHom ℚ K₆ Ω
    have : IsSplittingField ℚ K₆ (cyclotomic 6 ℚ) :=
      IsCyclotomicExtension.splitting_field_cyclotomic 6 ℚ K₆
    have H : emb.range ≤ M.toSubalgebra := by
      rw [← IsSplittingField.adjoin_rootSet_eq_range K₆ (cyclotomic 6 ℚ) emb]
      apply Algebra.adjoin_le
      intro y hy
      change _ ∈ M
      apply subset_adjoin ℚ (f.rootSet Ω)
      rw [mem_rootSet_of_ne hmon.ne_zero]
      have e := (mem_rootSet_of_ne (cyclotomic.monic 6 ℚ).ne_zero).mp hy
      simp only [f,kummer_one_eq,map_mul,e,zero_mul]
    exact H ⟨x,rfl⟩
  have hfield : IsSplittingField ℚ L f := by
    change IsSplittingField ℚ (L.restrictScalars ℚ) f
    have hAlg : (L.restrictScalars ℚ).algebra' = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
    have hmap : @algebraMap ℚ (L.restrictScalars ℚ) _ _ (L.restrictScalars ℚ).algebra' =
        algebraMap ℚ L := Subsingleton.elim _ _
    rw [← hAlg]; apply IntermediateField.isSplittingField_iff.mpr
    refine ⟨by rw [hmap]; exact spl, le_antisymm ?_ (adjoin_le_iff.mpr ?_)⟩
    · let MK := M.toSubfield.toIntermediateField base_mem
      change L ≤ MK
      apply adjoin_le_iff.mpr
      rintro y (rfl : y = a)
      change _ ∈ M
      apply subset_adjoin ℚ (f.rootSet Ω)
      rw [mem_rootSet_of_ne hmon.ne_zero]
      simp [f,kummer_one_eq,ha]
    · have hs := spl.map (algebraMap L Ω)
      rw [Polynomial.map_map] at hs
      have e : (algebraMap L Ω).comp (algebraMap ℚ L) = algebraMap ℚ Ω := Subsingleton.elim _ _
      rw [e] at hs
      exact (IntermediateField.splits_iff_mem (F := L.restrictScalars ℚ) hs).mp
        (by rw [hmap]; exact spl)
  change Module.finrank ℚ f.SplittingField = _
  exact ((IsSplittingField.algEquiv L f).toLinearEquiv.finrank_eq).symm.trans
    (sextic_eligible_degree Ω a ha)

open Erdos980.NaturalChebotarev RokickiConstant.IntegralSplitting

/-- Among all prime moduli, the sextic-eligible population has relative density 1/12. -/
theorem sextic_eligibility_density :
    Tendsto (fun X ↦ (RelativePrimeDensity.count Nat.Prime eligible X : ℝ) /
      ((Finset.range X).filter Nat.Prime).card) atTop (𝓝 (1 / 12)) := by
  classical
  let A := fun P : ℕ ↦ P.Prime ∧ P % 6 = 1 ∧ ∃ a : ZMod P, a ^ 6 = 2
  let f := kummerIntegralPolynomial 6 1
  have hm : f.Monic := by
    dsimp [f,kummerIntegralPolynomial]
    exact (cyclotomic.monic _ _).mul (monic_prod_of_monic _ _ (fun _ _ ↦
      monic_X_pow_sub_C _ (by decide : 6 ≠ 0)))
  have hs := prime_ratio_of_reduction hm A (fun P h ↦ h.1) ({2,3} : Set ℕ) (by simp) (by
    intro P hp h2
    let : Fact P.Prime := ⟨hp⟩
    have hn : ¬ P ∣ 6 := by
      intro hd
      rcases hp.dvd_mul.mp (show P ∣ 2 * 3 from hd) with h | h
      · exact h2 (Or.inl (((Nat.dvd_prime Nat.prime_two).mp h).resolve_left hp.ne_one))
      · exact h2 (Or.inr (((Nat.dvd_prime (by decide : Nat.Prime 3)).mp h).resolve_left hp.ne_one))
    rw [show reduction P f = finiteFieldPatternPolynomial P 6 1 from
      kummerIntegralPolynomial_map_zmod ..]
    have H (he : Erdos980.Eligible 6 P) : (finiteFieldPatternPolynomial P 6 1).Splits ↔
        ∀ j < 1, ∃ b : ZMod P, b ^ 6 = rationalPrime j := by
      obtain ⟨z,hz⟩ := GoodPrimeBridge.exists_isPrimitiveRoot_zmod_of_eligible (by decide : 2 ≤ 6) he
      exact finiteFieldPatternPolynomial_splits_iff (by decide : 0 < 6) hz 1
    constructor
    · intro h
      have he := GoodPrimeBridge.eligible_of_finiteFieldPatternPolynomial_splits hp (by decide : 0 < 6) hn h
      refine ⟨hp,he.2,?_⟩
      simpa [rationalPrime,Nat.nth_prime_zero_eq_two] using ((H he).mp h 0 (by decide))
    · rintro ⟨_,hm,ha⟩
      apply (H ⟨hp,hm⟩).mpr
      rintro j hj
      simpa [show j = 0 by omega,rationalPrime,Nat.nth_prime_zero_eq_two] using ha)
  have hd : Module.finrank ℚ (FieldOf f) = 12 := by
    unfold FieldOf rationalModel f
    rw [kummerIntegralPolynomial_map_rat]
    exact sextic_kummerDegree_one
  rw [hd] at hs
  have H := hs.div DyadicNonresidue.all_primes_scaled one_ne_zero
  norm_num at H ⊢
  apply H.congr'
  filter_upwards [erdos980Scale_eventually_ne_zero] with X hX
  have he : primeCount A X = RelativePrimeDensity.count Nat.Prime eligible X := by
    simp [primeCount,RelativePrimeDensity.count,eligible,A]
  change ((primeCount A X : ℝ) / erdos980Scale X) / (_ / erdos980Scale X) = _
  rw [he]
  field_simp

end RokickiConstant.SexticNonresidue
