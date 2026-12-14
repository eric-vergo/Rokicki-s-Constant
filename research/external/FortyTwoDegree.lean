/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.external.QuarticPolynomialDensity
import research.FortyTwoSquares

/-! # A prime witnessing quadratic disjointness for the 42nd-power tests -/

open Polynomial NumberField Chebotarev Erdos980 Erdos980.NaturalChebotarev
open RokickiConstant.IntegralSplitting
namespace RokickiConstant.FortyTwoNonresidue

/-- The two binomials impose the roots of unity and the radical test separately. -/
noncomputable def tests : ℤ[X] := (X ^ 42 - C 1) * (X ^ 42 - C 2)

theorem tests_monic : tests.Monic :=
  (monic_X_pow_sub_C _ (by decide)).mul (monic_X_pow_sub_C _ (by decide))

theorem tests_split {p : ℕ} (hp : p.Prime) (hn : ¬ p ∣ 42) :
    (reduction p tests).Splits ↔ eligible p := by
  let : Fact p.Prime := ⟨hp⟩
  have hs (he : Eligible 42 p) := GoodPrimeBridge.exists_isPrimitiveRoot_zmod_of_eligible
    (by decide : 2 ≤ 42) he
  simp only [reduction, tests, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow,
    map_X, Polynomial.map_C]
  rw [map_one, map_ofNat, splits_mul (X_pow_sub_C_ne_zero (by decide : 0 < 42) _)
      (X_pow_sub_C_ne_zero (by decide : 0 < 42) _)]
  constructor
  · rintro ⟨h₁, h₂⟩
    have hc := h₁.of_dvd (X_pow_sub_C_ne_zero (by decide : 0 < 42) (1 : ZMod p))
      (by simpa using cyclotomic.dvd_X_pow_sub_one 42 (ZMod p) :
        cyclotomic 42 (ZMod p) ∣ X ^ 42 - C 1)
    have he : Eligible 42 p := by
      apply GoodPrimeBridge.eligible_of_finiteFieldPatternPolynomial_splits
        (r := 0) hp (by decide) hn
      simpa [finiteFieldPatternPolynomial] using hc
    obtain ⟨z, hz⟩ := hs he
    exact ⟨hp, he.2, (X_pow_sub_C_splits_iff_isKthPower (by decide : 0 < 42) hz).mp h₂⟩
  · rintro ⟨_, h, a, ha⟩
    obtain ⟨z, hz⟩ := hs ⟨hp, h⟩
    exact ⟨X_pow_sub_C_splits_of_isPrimitiveRoot hz (one_pow _),
      X_pow_sub_C_splits_of_isPrimitiveRoot hz ha⟩

private theorem no_collision {R k : Type*} [CommRing R] [IsDomain R] [Field k]
    (φ : R →+* k) (hn : (42 : k) ≠ 0) {x y : R} (he : x ^ 42 = y ^ 42)
    (hy : φ y ≠ 0) (h : φ x = φ y) : x = y := by
  by_contra hne
  have hg := geom_sum₂_mul x y 42
  rw [he, sub_self] at hg
  have hz := congrArg φ ((mul_eq_zero.mp hg).resolve_right (sub_ne_zero.mpr hne))
  simp only [map_sum, map_mul, map_pow, h, geom_sum₂_self, map_zero] at hz
  exact mul_ne_zero (by simpa using hn : (↑(42 : ℕ) : k) ≠ 0) (pow_ne_zero _ hy) hz

private theorem eval_tests {R : Type*} [CommRing R] [IsDomain R] (x : R)
    (h : aeval x tests = 0) : x ^ 42 = 1 ∨ x ^ 42 = 2 := by
  unfold tests at h
  rw [map_mul, map_sub, map_sub, map_pow, aeval_X, aeval_C, aeval_C,
    map_one, map_ofNat, mul_eq_zero, sub_eq_zero, sub_eq_zero] at h
  exact h

set_option maxHeartbeats 800000 in
-- The number field, its integral model and the residue field share nested coercions.
/-- The Frobenius at 2143 fixes each defining root, yet negates any square root of minus one.
This uses the local equations directly, without discarding an unspecified finite bad set. -/
theorem neg_one_nonsquare (i : FieldOf tests) : i ^ 2 ≠ -1 := by
  intro hi
  let K := FieldOf tests
  have hp := both_patterns_occur.1.1.1
  let : (SplitTransfer.rationalIdeal 2143).IsPrime := SplitTransfer.rationalIdeal_isPrime hp
  have h0 : SplitTransfer.rationalIdeal 2143 ≠ ⊥ := by
    intro h
    have hn := congrArg Ideal.absNorm h
    rw [SplitTransfer.absNorm_rationalIdeal, Ideal.absNorm_bot] at hn
    exact hp.ne_zero hn
  obtain ⟨P, hP, hlo, hP0⟩ := exists_prime_liesOver ℚ K _ h0
  let : P.IsPrime := hP
  let : P.IsMaximal := hP.isMaximal hP0
  let : P.LiesOver (SplitTransfer.rationalIdeal 2143) := hlo
  let : Finite (𝓞 K ⧸ P) := P.finiteQuotientOfFreeOfNeBot hP0
  let : Field (𝓞 K ⧸ P) := Ideal.Quotient.field P
  let φ := Ideal.Quotient.mk P
  have hp0 : (↑(2143 : ℕ) : 𝓞 K ⧸ P) = 0 := by
    rw [← map_natCast φ, Ideal.Quotient.eq_zero_iff_mem]
    exact (Ideal.mem_of_liesOver (P := P) (p := SplitTransfer.rationalIdeal 2143)
      (↑(2143 : ℕ) : 𝓞 ℚ)).mp (Ideal.subset_span (by simp))
  let : CharP (𝓞 K ⧸ P) 2143 := (CharP.charP_iff_prime_eq_zero hp).2 hp0
  have hn : (42 : 𝓞 K ⧸ P) ≠ 0 := by
    simpa using (mt (CharP.cast_eq_zero_iff (𝓞 K ⧸ P) 2143 42).mp (by decide))
  have ht : (2 : 𝓞 K ⧸ P) ≠ 0 := by
    simpa using (mt (CharP.cast_eq_zero_iff (𝓞 K ⧸ P) 2143 2).mp (by decide))
  let σ : Gal(K/ℚ) := arithFrobAt (𝓞 ℚ) Gal(K/ℚ) P
  have hσ : IsArithFrobAt (𝓞 ℚ) σ P :=
    IsArithFrobAt.arithFrobAt (𝓞 ℚ) Gal(K/ℚ) P
  have hid : σ = 1 := by
    by_contra hne
    obtain ⟨x, hx⟩ := exists_root_moved (f := tests) σ hne
    have hm := rootDifference_mem_of_splits hp tests_monic P hP0 hlo σ hσ
      ((tests_split hp (by decide)).mpr both_patterns_occur.1.1) x
    rw [← Ideal.Quotient.eq_zero_iff_mem, rootDifference, map_sub, sub_eq_zero] at hm
    let y := rootInteger tests_monic x
    have hy := eval_tests y (aeval_rootInteger_eq_zero tests_monic x)
    have he : (RingOfIntegers.mapRingEquiv σ.toRingEquiv y)^42 = y^42 := by
      rw [← map_pow]
      rcases hy with h | h <;> simp [h, map_ofNat]
    have hy0 : φ y ≠ 0 := by
      intro h
      have hz : φ (y ^ 42) = 0 := by simp [h]
      rcases hy with e | e <;> simp [e, map_ofNat, ht] at hz
    exact hx (congrArg (fun z : 𝓞 K ↦ (z : K)) (no_collision φ hn he hy0 hm))
  let j : 𝓞 K := ⟨i, IsIntegral.of_pow (n := 2) (by decide) (by
    rw [hi]; exact isIntegral_one.neg)⟩
  have hj : j ^ 2 = -1 := RingOfIntegers.ext_iff.mpr hi
  have hc : Nat.card (𝓞 ℚ ⧸ P.under (𝓞 ℚ)) = 2143 := by
    rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, hlo.over.symm,
      SplitTransfer.absNorm_rationalIdeal]
  have e : φ j = φ j ^ 2143 := by
    rw [← hc, ← hσ.mk_apply j, hid]
    rfl
  have hj' : φ j ^ 2 = -1 := by rw [← map_pow, hj, map_neg, map_one]
  rw [show 2143 = 2 * 1071 + 1 from rfl, pow_succ, pow_mul, hj',
    (show Odd 1071 by decide).neg_one_pow, neg_one_mul] at e
  have hz : φ j = 0 := (mul_eq_zero.mp (show 2 * φ j = 0 by
    rw [two_mul, ← eq_neg_iff_add_eq_zero]; exact e)).resolve_left ht
  simp [hz] at hj'

set_option maxHeartbeats 800000 in
-- Comparing the two algebra structures on a tower through the adjoined root is expensive.
/-- Adding the quadratic test doubles the absolute degree when minus one is not a square. -/
theorem degree_mul_quadratic {f : ℚ[X]} (hf : f.Monic)
    (K : Type) [Field K] [Algebra ℚ K] [IsSplittingField ℚ K f]
    (hn : ∀ x : K, x ^ 2 ≠ -1) :
    Module.finrank ℚ (f * (X ^ 2 - C (-1))).SplittingField =
      Module.finrank ℚ K * 2 := by
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  let q := X ^ 2 - C (-1 : K)
  have hq : Irreducible q := X_pow_sub_C_irreducible_of_prime Nat.prime_two hn
  let : Fact (Irreducible q) := ⟨hq⟩
  let L := AdjoinRoot q
  let : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  let j := AdjoinRoot.root q
  have hj : j ^ 2 = -1 := by
    have h : aeval j q = 0 := (AdjoinRoot.aeval_eq _).trans (AdjoinRoot.mk_self)
    exact eq_neg_of_add_eq_zero_left (by simpa [q] using h)
  let g := X ^ 2 - C (-1 : ℚ)
  have hm := hf.mul (show g.Monic from monic_X_pow_sub_C _ (by decide))
  have hL : IsSplittingField ℚ L (f * g) := by
    constructor
    · rw [Polynomial.map_mul]
      have hs := (IsSplittingField.splits K f).map (algebraMap K L)
      rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq ℚ K L] at hs
      apply hs.mul
      unfold g
      rw [Polynomial.map_sub, Polynomial.map_pow, map_X, Polynomial.map_C, map_neg, map_one]
      exact X_pow_sub_C_splits_of_isPrimitiveRoot (IsPrimitiveRoot.neg_one 0 (by decide)) hj
    · let M := Algebra.adjoin ℚ ((f * g).rootSet L)
      have hr : (IsScalarTower.toAlgHom ℚ K L).range ≤ M := by
        rw [← IsSplittingField.adjoin_rootSet_eq_range K f]
        apply Algebra.adjoin_mono
        intro x hx
        rw [mem_rootSet_of_ne hm.ne_zero]
        simp only [map_mul, (mem_rootSet_of_ne hf.ne_zero).mp hx, zero_mul]
      have hjM : j ∈ M := by
        apply Algebra.subset_adjoin
        rw [mem_rootSet_of_ne hm.ne_zero]
        simp [g, hj]
      apply eq_top_iff.mpr
      intro x _
      have hx : x ∈ Algebra.adjoin K ({j} : Set L) := by
        rw [AdjoinRoot.adjoinRoot_eq_top]; trivial
      refine Algebra.adjoin_induction (p := fun x _ ↦ x ∈ M) ?_ ?_
        (fun _ _ _ _ ↦ M.add_mem) (fun _ _ _ _ ↦ M.mul_mem) hx
      · rintro y (rfl : y = j)
        exact hjM
      · exact fun r ↦ hr ⟨r, rfl⟩
  have hd : Module.finrank K L = 2 := by
    rw [(AdjoinRoot.powerBasis hq.ne_zero).finrank]
    exact natDegree_X_pow_sub_C ..
  exact ((IsSplittingField.algEquiv L (f * g)).toLinearEquiv.finrank_eq).symm.trans
    ((Module.finrank_mul_finrank ℚ K L).symm.trans (by rw [hd]))

/-- The additional binomial singles out primes congruent to one modulo four. -/
noncomputable def positiveTests : ℤ[X] := tests * (X ^ 2 - C (-1))

theorem positiveTests_monic : positiveTests.Monic :=
  tests_monic.mul (monic_X_pow_sub_C _ (by decide))

theorem positiveTests_degree :
    Module.finrank ℚ (FieldOf positiveTests) = Module.finrank ℚ (FieldOf tests) * 2 := by
  unfold FieldOf rationalModel positiveTests
  rw [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, map_neg, map_one]
  exact @degree_mul_quadratic _ (tests_monic.map _) (FieldOf tests) _ _
    (IsSplittingField.splittingField _) neg_one_nonsquare

end RokickiConstant.FortyTwoNonresidue
