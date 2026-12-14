/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.external.FortyTwoFrobenius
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

theorem eval_tests {R : Type*} [CommRing R] [IsDomain R] (x : R)
    (h : aeval x tests = 0) : x ^ 42 = 1 ∨ x ^ 42 = 2 := by
  unfold tests at h
  rw [map_mul, map_sub, map_sub, map_pow, aeval_X, aeval_C, aeval_C,
    map_one, map_ofNat, mul_eq_zero, sub_eq_zero, sub_eq_zero] at h
  exact h

/-- Frobenius at 2143 excludes a square root of minus one from the eligibility field. -/
theorem neg_one_nonsquare (i : FieldOf tests) : i ^ 2 ≠ -1 := by
  have hp := both_patterns_occur.1.1.1
  let : Fact (Nat.Prime 2143) := ⟨hp⟩
  have ha : ¬ IsSquare ((-1 : ℤ) : ZMod 2143) := by
    rw [Int.cast_neg, Int.cast_one, ZMod.exists_sq_eq_neg_one_iff]
    decide
  rw [← Int.cast_one (R := FieldOf tests), ← Int.cast_neg]
  apply nonsquare_of_residue tests_monic hp (by decide) _ ha
  intro x hx
  rcases eval_tests x hx with h | h
  · exact ⟨1, by simpa using h, by simp, by simp⟩
  · refine ⟨2, by simpa using h, ?_, ?_⟩
    · decide
    · rw [Int.cast_ofNat, ZMod.exists_sq_eq_two_iff (by decide)]
      decide

set_option maxHeartbeats 800000 in
-- Comparing the two algebra structures on a tower through the adjoined root is expensive.
/-- Adding the quadratic test doubles the absolute degree for a nonsquare integer. -/
theorem degree_mul_quadratic {f : ℚ[X]} (hf : f.Monic)
    (K : Type) [Field K] [Algebra ℚ K] [IsSplittingField ℚ K f]
    (a : ℤ) (hn : ∀ x : K, x ^ 2 ≠ a) :
    Module.finrank ℚ (f * (X ^ 2 - C (a : ℚ))).SplittingField =
      Module.finrank ℚ K * 2 := by
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  let q := X ^ 2 - C (a : K)
  have hq : Irreducible q := X_pow_sub_C_irreducible_of_prime Nat.prime_two hn
  let : Fact (Irreducible q) := ⟨hq⟩
  let L := AdjoinRoot q
  let : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  let j := AdjoinRoot.root q
  have hj : j ^ 2 = (a : L) := by
    have h : aeval j q = 0 := (AdjoinRoot.aeval_eq _).trans (AdjoinRoot.mk_self)
    simpa [q, sub_eq_zero] using h
  let g := X ^ 2 - C (a : ℚ)
  have hm := hf.mul (show g.Monic from monic_X_pow_sub_C _ (by decide))
  have hL : IsSplittingField ℚ L (f * g) := by
    constructor
    · rw [Polynomial.map_mul]
      have hs := (IsSplittingField.splits K f).map (algebraMap K L)
      rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq ℚ K L] at hs
      apply hs.mul
      unfold g
      rw [Polynomial.map_sub, Polynomial.map_pow, map_X, Polynomial.map_C, map_intCast]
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
  have h := @degree_mul_quadratic _ (tests_monic.map (Int.castRingHom ℚ)) (FieldOf tests) _ _
    (IsSplittingField.splittingField _) (-1) (by simpa using neg_one_nonsquare)
  simpa using! h

end RokickiConstant.FortyTwoNonresidue
