/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.external.EvenSquareKernel
import research.external.EvenSquareTargets
import research.external.FortyTwoDegree

/-! # A splitting polynomial for even-power eligibility and further square tests -/

open Polynomial Erdos980 RokickiConstant.IntegralSplitting
namespace RokickiConstant.EvenSquares

/-- Roots of unity, the full radical of two, and a finite set of quadratic tests. -/
noncomputable def tests (b : ℕ) (S : Finset ℤ) : ℤ[X] :=
  (X ^ b - C 1) * (X ^ b - C 2) * ∏ a ∈ S, (X ^ 2 - C a)

theorem tests_monic {b : ℕ} (hb : 2 ≤ b) (S : Finset ℤ) : (tests b S).Monic :=
  ((monic_X_pow_sub_C _ (by omega)).mul (monic_X_pow_sub_C _ (by omega))).mul
    (monic_prod_of_monic _ _ fun _ _ ↦ monic_X_pow_sub_C _ (by decide))

private theorem tests_insert (b : ℕ) (S : Finset ℤ) {a : ℤ} (h : a ∉ S) :
    tests b (insert a S) = tests b S * (X ^ 2 - C a) := by
  rw [tests, tests, Finset.prod_insert h, mul_left_comm, mul_comm (X ^ 2 - C a)]

private theorem base_split {b p : ℕ} (hb : 2 ≤ b) (hp : p.Prime) (hn : ¬ p ∣ b) :
    (reduction p (tests b ∅)).Splits ↔ eligible b p := by
  let : Fact p.Prime := ⟨hp⟩
  have hpos : 0 < b := by omega
  have hs (he : Eligible b p) := GoodPrimeBridge.exists_isPrimitiveRoot_zmod_of_eligible hb he
  simp only [reduction, tests, Finset.prod_empty, mul_one, Polynomial.map_mul, Polynomial.map_sub,
    Polynomial.map_pow, map_X, Polynomial.map_C]
  rw [map_one, map_ofNat, splits_mul (X_pow_sub_C_ne_zero hpos _) (X_pow_sub_C_ne_zero hpos _)]
  constructor
  · rintro ⟨h₁, h₂⟩
    have hc := h₁.of_dvd (X_pow_sub_C_ne_zero hpos (1 : ZMod p))
      (by simpa using cyclotomic.dvd_X_pow_sub_one b (ZMod p) :
        cyclotomic b (ZMod p) ∣ X ^ b - C 1)
    have he : Eligible b p := by
      apply GoodPrimeBridge.eligible_of_finiteFieldPatternPolynomial_splits (r := 0) hp hpos hn
      simpa [finiteFieldPatternPolynomial] using hc
    obtain ⟨z, hz⟩ := hs he
    exact ⟨hp, Eq.trans he.2 (Nat.mod_eq_of_lt hb),
      (X_pow_sub_C_splits_iff_isKthPower hpos hz).mp h₂⟩
  · rintro ⟨_, h, x, hx⟩
    obtain ⟨z, hz⟩ := hs ⟨hp, h.trans (Nat.mod_eq_of_lt hb).symm⟩
    exact ⟨X_pow_sub_C_splits_of_isPrimitiveRoot hz (one_pow _),
      X_pow_sub_C_splits_of_isPrimitiveRoot hz hx⟩

theorem tests_split {b p : ℕ} (hb : 2 ≤ b) (hev : Even b) (S : Finset ℤ)
    (hp : p.Prime) (hn : ¬ p ∣ b) :
    (reduction p (tests b S)).Splits ↔ eligible b p ∧ ∀ a ∈ S, IsSquare (a : ZMod p) := by
  let : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by rintro rfl; exact hn (even_iff_two_dvd.mp hev)
  induction S using Finset.induction_on with
  | empty => simpa using base_split hb hp hn
  | @insert a S h ih =>
    rw [tests_insert b S h]
    unfold reduction at ih ⊢
    rw [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, map_X,
      Polynomial.map_C, splits_mul ((tests_monic hb S).map _).ne_zero
        (X_pow_sub_C_ne_zero (by decide : 0 < 2) _)]
    refine (and_congr_left' ih).trans ?_
    rw [X_pow_sub_C_splits_iff_isKthPower (by decide : 0 < 2) (IsPrimitiveRoot.neg_one p hp2)]
    have hs : IsKthPower 2 (a : ZMod p) ↔ IsSquare (a : ZMod p) :=
      ⟨fun ⟨x, hx⟩ ↦ ⟨x, hx.symm.trans (pow_two _)⟩,
        fun ⟨x, hx⟩ ↦ ⟨x, (pow_two _).trans hx.symm⟩⟩
    rw [show Int.castRingHom (ZMod p) a = (a : ZMod p) from rfl, hs, Finset.forall_mem_insert]
    tauto

private theorem radical_dvd (b : ℕ) (S : Finset ℤ) {K : Type} [Field K] (φ : ℚ →+* K) :
    X ^ b - C (2 : K) ∣ (rationalModel (tests b S)).map φ := by
  unfold rationalModel tests
  rw [Polynomial.map_map, Polynomial.map_mul, Polynomial.map_mul]
  apply dvd_mul_of_dvd_left
  apply dvd_mul_of_dvd_right
  rw [Polynomial.map_sub, Polynomial.map_pow, map_X, Polynomial.map_C,
    map_ofNat (φ.comp (Int.castRingHom ℚ)) 2]

private theorem radical {b : ℕ} (hb : 2 ≤ b) (S : Finset ℤ) :
    ∃ x : FieldOf (tests b S), x ^ b = 2 := by
  let K := FieldOf (tests b S)
  have hpos : 0 < b := by omega
  have hs : (X ^ b - C (2 : K)).Splits := by
    have H := SplittingField.splits (rationalModel (tests b S))
    apply H.of_dvd (((tests_monic hb S).map _).map _).ne_zero
    exact radical_dvd b S _
  obtain ⟨x, hx⟩ := hs.exists_eval_eq_zero (by
    rw [degree_X_pow_sub_C hpos]; exact_mod_cast hpos.ne')
  exact ⟨x, by simpa [sub_eq_zero] using hx⟩

private theorem test_root {b : ℕ} {S : Finset ℤ} {R : Type*} [CommRing R] [IsDomain R] (x : R)
    (hx : aeval x (tests b S) = 0) :
    x ^ b = 1 ∨ x ^ b = 2 ∨ ∃ d ∈ S, x ^ 2 = d := by
  rw [tests, map_mul, map_mul, map_sub, map_sub, map_pow, aeval_X, aeval_C, aeval_C, map_one,
    map_ofNat, map_prod, mul_eq_zero, mul_eq_zero, Finset.prod_eq_zero_iff, sub_eq_zero,
    sub_eq_zero, or_assoc] at hx
  exact hx.imp_right (Or.imp_right fun ⟨d, hd, h⟩ ↦
    ⟨d, hd, by rwa [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] at h⟩)

/-- A witness for one additional sign doubles the absolute splitting-field degree. -/
theorem degree_step {b p : ℕ} (hb : 2 ≤ b) (hev : Even b) {S : Finset ℤ} {a : ℤ}
    (h : a ∉ S) (hp : p.Prime) (hp1 : p % b = 1) (h2 : IsSquare (2 : ZMod p))
    (hs : ∀ d ∈ S, (d : ZMod p) ≠ 0 ∧ IsSquare (d : ZMod p)) (ha : ¬ IsSquare (a : ZMod p)) :
    Module.finrank ℚ (FieldOf (tests b (insert a S))) =
      Module.finrank ℚ (FieldOf (tests b S)) * 2 := by
  obtain ⟨x, hx⟩ := radical hb S
  have hn := nonsquare_in_radical_field hb hev hp hp1 h2 x hx (fun y ↦ by
    have he := (Polynomial.mem_rootSet.mp y.2).2
    have hy : aeval y.1 (tests b S) = 0 := by
      rw [aeval_def, eval₂_eq_eval_map] at he ⊢
      unfold rationalModel at he
      rw [Polynomial.map_map] at he
      exact he
    exact (test_root y.1 hy).imp_right (Or.imp_right fun ⟨d, hd, e⟩ ↦ ⟨d, e, hs d hd⟩)) ha
  have H := @FortyTwoNonresidue.degree_mul_quadratic _
    ((tests_monic hb S).map (Int.castRingHom ℚ)) (FieldOf (tests b S)) _ _
    (IsSplittingField.splittingField _) a hn
  unfold FieldOf rationalModel
  rw [tests_insert b S h, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, map_X,
    Polynomial.map_C]
  exact H

end RokickiConstant.EvenSquares
