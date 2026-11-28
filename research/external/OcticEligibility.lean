/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import BoundedGaps.PrimeNumberTheorem.Analytic.PrimeCounting
import research.external.OcticEligibleDegree
import research.external.QuarticPolynomialDensity
import research.DyadicSplittingTargets

/-! # Natural density of the octic-eligible primes -/

open Polynomial IntermediateField Erdos980 Filter
open scoped Topology
namespace RokickiConstant.DyadicNonresidue

local notation "K₈" => CyclotomicField 8 ℚ

private theorem kummer_one_eq :
    kummerFieldPolynomial 8 1 = cyclotomic 8 ℚ * (X ^ 8 - C 2) := by
  simp [kummerFieldPolynomial, rationalPrime, Nat.nth_prime_zero_eq_two,
    show C (2 : ℚ) = (2 : ℚ[X]) from map_ofNat C 2]

private theorem splits_in (F : Type*) [Field F] [CharZero F] (z b : F)
    (hz : IsPrimitiveRoot z 8) (hb : b^8 = 2) :
    ((kummerFieldPolynomial 8 1).map (algebraMap ℚ F)).Splits := by
  rw [kummer_one_eq, Polynomial.map_mul, map_cyclotomic, Polynomial.map_sub,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, map_ofNat]
  have hc : (cyclotomic 8 F).Splits := (X_pow_sub_one_splits hz).of_dvd
    (X_pow_sub_C_ne_zero (by decide : 0 < 8) (1 : F)) (cyclotomic.dvd_X_pow_sub_one 8 F)
  exact hc.mul (X_pow_sub_C_splits_of_isPrimitiveRoot hz hb)

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Canonical splitting-field version of the octic eligibility degree. -/
theorem octic_kummerDegree_one : kummerDegree 8 1 = 16 := by
  classical
  let : Algebra ℚ K₈ := CyclotomicField.algebra 8 ℚ
  let Ω := AlgebraicClosure K₈
  let : Algebra ℚ Ω := DivisionRing.toRatAlgebra
  let : IsScalarTower ℚ K₈ Ω := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (2 : Ω) (by decide : 0 < 8)
  let L := adjoin K₈ {a}
  let f := kummerFieldPolynomial 8 1
  have hmon : f.Monic := by
    dsimp [f]; rw [kummer_one_eq]
    exact (cyclotomic.monic _ _).mul (monic_X_pow_sub_C _ (by decide))
  have hz := IsCyclotomicExtension.zeta_spec 8 ℚ K₈
  let α : L := ⟨a, subset_adjoin _ _ (Set.mem_singleton _)⟩
  have haL : α ^ 8 = 2 := Subtype.ext ha
  have hzL := hz.map_of_injective (algebraMap K₈ L).injective
  have spl : (f.map (algebraMap ℚ L)).Splits := splits_in L _ α hzL haL
  let M := adjoin ℚ (f.rootSet Ω)
  have base_mem (x : K₈) : algebraMap K₈ Ω x ∈ M := by
    let emb := IsScalarTower.toAlgHom ℚ K₈ Ω
    have : IsSplittingField ℚ K₈ (cyclotomic 8 ℚ) :=
      IsCyclotomicExtension.splitting_field_cyclotomic 8 ℚ K₈
    have H : emb.range ≤ M.toSubalgebra := by
      rw [← IsSplittingField.adjoin_rootSet_eq_range K₈ (cyclotomic 8 ℚ) emb]
      apply Algebra.adjoin_le
      intro y hy
      change _ ∈ M
      apply subset_adjoin ℚ (f.rootSet Ω)
      rw [mem_rootSet_of_ne hmon.ne_zero]
      have e := (mem_rootSet_of_ne (cyclotomic.monic 8 ℚ).ne_zero).mp hy
      simp [f,kummer_one_eq,aeval_mul,e]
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
    (octic_eligible_degree Ω a ha)

open Erdos980.NaturalChebotarev RokickiConstant.IntegralSplitting

/-- Prime counts with the strict height cutoff are asymptotic to X/log X. -/
theorem all_primes_scaled :
    Tendsto (fun X ↦ (((Finset.range X).filter Nat.Prime).card : ℝ) / erdos980Scale X)
      atTop (𝓝 1) := by
  have h := ratio_tendsto_of_isEquivalent_const_mul (scale := erdos980Scale)
    (δ := 1) one_ne_zero eventually_pntMain_ne_zero
    (by simpa [erdos980Scale] using BoundedGaps.PrimeNumberTheorem.primeCounting_natCast_isEquivalent)
  have H := (h.comp (tendsto_sub_atTop_nat 1)).mul GoodPrimeBridge.erdos980Scale_sub_one_ratio_tendsto_one
  rw [one_mul] at H
  apply H.congr'
  filter_upwards [eventually_ge_atTop 1, (tendsto_sub_atTop_nat 1).eventually erdos980Scale_eventually_ne_zero]
    with X hX he
  change (Nat.primeCounting (X - 1) : ℝ) / erdos980Scale (X - 1) *
    (erdos980Scale (X - 1) / erdos980Scale X) = _
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range,
    show X - 1 + 1 = X by omega]
  field_simp

/-- Among all prime moduli, the octic-eligible population has relative density 1/16. -/
theorem octic_eligibility_density :
    Tendsto (fun X ↦ (testCount 3 0 Fin.elim0 X : ℝ) /
      ((Finset.range X).filter Nat.Prime).card) atTop (𝓝 (1 / 16)) := by
  classical
  let A := fun P : ℕ ↦ P.Prime ∧ P % 8 = 1 ∧ ∃ a : ZMod P, a ^ 8 = 2
  let f := kummerIntegralPolynomial 8 1
  have hm : f.Monic := by
    dsimp [f,kummerIntegralPolynomial]
    exact (cyclotomic.monic _ _).mul (monic_prod_of_monic _ _ (fun _ _ ↦
      monic_X_pow_sub_C _ (by decide : 8 ≠ 0)))
  have hs := prime_ratio_of_reduction hm A (fun P h ↦ h.1) {2} (Set.finite_singleton _) (by
    intro P hp h2
    let : Fact P.Prime := ⟨hp⟩
    have hn : ¬ P ∣ 8 := by
      intro hd
      have : P ∣ 2 := hp.dvd_of_dvd_pow (show P ∣ 2^3 from hd)
      exact h2 ((Nat.dvd_prime Nat.prime_two).mp this |>.resolve_left hp.ne_one)
    rw [show reduction P f = finiteFieldPatternPolynomial P 8 1 from
      kummerIntegralPolynomial_map_zmod ..]
    have H (he : Erdos980.Eligible 8 P) : (finiteFieldPatternPolynomial P 8 1).Splits ↔
        ∀ j < 1, ∃ b : ZMod P, b ^ 8 = rationalPrime j := by
      obtain ⟨z,hz⟩ := GoodPrimeBridge.exists_isPrimitiveRoot_zmod_of_eligible (by decide : 2 ≤ 8) he
      exact finiteFieldPatternPolynomial_splits_iff (by decide : 0 < 8) hz 1
    constructor
    · intro h
      have he := GoodPrimeBridge.eligible_of_finiteFieldPatternPolynomial_splits hp (by decide : 0 < 8) hn h
      refine ⟨hp,he.2,?_⟩
      simpa [rationalPrime,Nat.nth_prime_zero_eq_two] using ((H he).mp h 0 (by decide))
    · rintro ⟨_,hm,ha⟩
      apply (H ⟨hp,hm⟩).mpr
      rintro j hj
      simpa [show j = 0 by omega,rationalPrime,Nat.nth_prime_zero_eq_two] using ha)
  have hd : Module.finrank ℚ (FieldOf f) = 16 := by
    unfold FieldOf rationalModel f
    rw [kummerIntegralPolynomial_map_rat]
    exact octic_kummerDegree_one
  rw [hd] at hs
  have H := hs.div all_primes_scaled one_ne_zero
  norm_num at H ⊢
  apply H.congr'
  filter_upwards [erdos980Scale_eventually_ne_zero] with X hX
  have he : primeCount A X = testCount 3 0 Fin.elim0 X := by
    simp [primeCount,testCount,A]
  change ((primeCount A X : ℝ) / erdos980Scale X) / (_ / erdos980Scale X) = _
  rw [he]
  field_simp

end RokickiConstant.DyadicNonresidue
