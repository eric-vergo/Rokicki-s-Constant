/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.external.QuarticPolynomialDensity
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-! # Detecting quadratic extensions by the twenty-first power of Frobenius -/

open Polynomial NumberField Chebotarev Erdos980.NaturalChebotarev
open RokickiConstant.IntegralSplitting
namespace RokickiConstant.FortyTwoNonresidue

private theorem no_collision {R k : Type*} [CommRing R] [IsDomain R] [Field k]
    (φ : R →+* k) (hn : (42 : k) ≠ 0) {x y : R} (he : x ^ 42 = y ^ 42)
    (hy : φ y ≠ 0) (h : φ x = φ y) : x = y := by
  by_contra hne
  have hg := geom_sum₂_mul x y 42
  rw [he, sub_self] at hg
  have hz := congrArg φ ((mul_eq_zero.mp hg).resolve_right (sub_ne_zero.mpr hne))
  simp only [map_sum, map_mul, map_pow, h, geom_sum₂_self, map_zero] at hz
  exact mul_ne_zero (by simpa using hn : (↑(42 : ℕ) : k) ≠ 0) (pow_ne_zero _ hy) hz

private theorem frobenius_power {K k : Type} [Field K] [Field k] [Algebra ℚ K]
    {p : ℕ} (hp : p % 42 = 1) (φ : 𝓞 K →+* k) (σ : Gal(K/ℚ))
    (hσ : ∀ y, φ (RingOfIntegers.mapRingEquiv σ.toRingEquiv y) = φ y ^ p)
    (x : 𝓞 K) {d : ℤ} (hx : x ^ 42 = d) :
    φ (RingOfIntegers.mapRingEquiv (σ ^ 21).toRingEquiv x) =
      φ x * (d : k) ^ (p / 2) := by
  have H (n : ℕ) : φ (RingOfIntegers.mapRingEquiv (σ ^ n).toRingEquiv x) =
      φ x * ((d : k) ^ (p / 42)) ^ n := by
    induction n with
    | zero =>
      rw [pow_zero, pow_zero, mul_one]
      rfl
    | succ n ih =>
      let y := RingOfIntegers.mapRingEquiv (σ ^ n).toRingEquiv x
      have hy : y ^ 42 = d := by
        unfold y
        rw [← map_pow, hx, map_intCast]
      have he : φ y ^ p = φ y * (d : k) ^ (p / 42) := by
        conv_lhs => arg 2; rw [show p = 42 * (p / 42) + 1 by omega]
        rw [pow_succ', pow_mul, ← map_pow, hy, map_intCast]
      rw [pow_succ', pow_succ, ← mul_assoc, ← ih]
      exact (hσ y).trans he
  rw [H, ← pow_mul, show p / 42 * 21 = p / 2 by omega]

set_option maxHeartbeats 800000 in
-- The proof moves between integral, residue and number field versions of the same roots.
/-- If every defining root has 42nd power a nonzero square modulo p, its Frobenius
orbit becomes stationary under the 21st power. A nonsquare modulo p stays a nonsquare
in the splitting field. No assumption on the ramification of p is needed. -/
theorem nonsquare_of_residue {f : ℤ[X]} (hf : f.Monic) {p : ℕ} (hp : p.Prime)
    (hp42 : p % 42 = 1)
    (hroots : ∀ x : 𝓞 (FieldOf f), aeval x f = 0 →
      ∃ d : ℤ, x ^ 42 = d ∧ (d : ZMod p) ≠ 0 ∧ IsSquare (d : ZMod p))
    {a : ℤ} (ha : ¬ IsSquare (a : ZMod p)) (i : FieldOf f) : i ^ 2 ≠ a := by
  intro hi
  let K := FieldOf f
  let : Fact p.Prime := ⟨hp⟩
  have hp42' : 42 < p := by have := hp.two_le; omega
  let : (SplitTransfer.rationalIdeal p).IsPrime := SplitTransfer.rationalIdeal_isPrime hp
  have h0 : SplitTransfer.rationalIdeal p ≠ ⊥ := by
    intro h
    have hn := congrArg Ideal.absNorm h
    rw [SplitTransfer.absNorm_rationalIdeal, Ideal.absNorm_bot] at hn
    exact hp.ne_zero hn
  obtain ⟨P, hP, hlo, hP0⟩ := exists_prime_liesOver ℚ K _ h0
  let : P.IsPrime := hP
  let : P.IsMaximal := hP.isMaximal hP0
  let : P.LiesOver (SplitTransfer.rationalIdeal p) := hlo
  let : Finite (𝓞 K ⧸ P) := P.finiteQuotientOfFreeOfNeBot hP0
  let : Field (𝓞 K ⧸ P) := Ideal.Quotient.field P
  let φ := Ideal.Quotient.mk P
  have hp0 : (↑(p : ℕ) : 𝓞 K ⧸ P) = 0 := by
    rw [← map_natCast φ, Ideal.Quotient.eq_zero_iff_mem]
    exact (Ideal.mem_of_liesOver (P := P) (p := SplitTransfer.rationalIdeal p)
      (↑(p : ℕ) : 𝓞 ℚ)).mp (Ideal.subset_span (by simp))
  let : CharP (𝓞 K ⧸ P) p := (CharP.charP_iff_prime_eq_zero hp).2 hp0
  have hn : (42 : 𝓞 K ⧸ P) ≠ 0 := by
    simpa using (mt (CharP.cast_eq_zero_iff (𝓞 K ⧸ P) p 42).mp
      (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)))
  have ht : (2 : 𝓞 K ⧸ P) ≠ 0 := by
    simpa using (mt (CharP.cast_eq_zero_iff (𝓞 K ⧸ P) p 2).mp
      (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)))
  let σ : Gal(K/ℚ) := arithFrobAt (𝓞 ℚ) Gal(K/ℚ) P
  have hσ : IsArithFrobAt (𝓞 ℚ) σ P :=
    IsArithFrobAt.arithFrobAt (𝓞 ℚ) Gal(K/ℚ) P
  have hc : Nat.card (𝓞 ℚ ⧸ P.under (𝓞 ℚ)) = p := by
    rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, hlo.over.symm,
      SplitTransfer.absNorm_rationalIdeal]
  have hpow := frobenius_power hp42 φ σ (fun y ↦ by rw [← hc]; exact hσ.mk_apply y)
  let ψ : ZMod p →+* (𝓞 K ⧸ P) := ZMod.castHom dvd_rfl _
  have hne {d : ℤ} (hd : (d : ZMod p) ≠ 0) : (d : 𝓞 K ⧸ P) ≠ 0 := by
    rw [← map_intCast ψ, ← map_zero ψ]
    exact ψ.injective.ne hd
  have hid : σ ^ 21 = 1 := by
    by_contra h
    obtain ⟨x, hx⟩ := exists_root_moved (f := f) _ h
    let y := rootInteger hf x
    obtain ⟨d, hyd, hd, hs⟩ := hroots y (aeval_rootInteger_eq_zero hf x)
    have hm := hpow y hyd
    have hsq := congrArg ψ ((ZMod.euler_criterion p hd).mp hs)
    rw [map_pow, map_intCast, map_one] at hsq
    rw [hsq, mul_one] at hm
    have he : (RingOfIntegers.mapRingEquiv (σ ^ 21).toRingEquiv y)^42 = y^42 := by
      rw [← map_pow, hyd, map_intCast]
    have hy : φ y ≠ 0 := by
      intro hzero
      have hd' := congrArg φ hyd
      rw [map_pow, map_intCast, hzero, zero_pow (by decide : 42 ≠ 0)] at hd'
      exact hne hd hd'.symm
    exact hx (congrArg (fun z : 𝓞 K ↦ (z : K)) (no_collision φ hn he hy hm))
  let j : 𝓞 K := ⟨i, IsIntegral.of_pow (n := 2) (by decide) (by
    rw [hi]; exact isIntegral_intCast a)⟩
  have hj : j ^ 2 = a := by
    apply RingOfIntegers.coe_injective
    rw [map_pow, map_intCast]
    exact hi
  have ha₀ : (a : ZMod p) ≠ 0 := by intro h; exact ha (by simp [h])
  have hneg := congrArg ψ ((ZMod.pow_div_two_eq_neg_one_or_one p ha₀).resolve_left
    (mt (ZMod.euler_criterion p ha₀).mpr ha))
  rw [map_pow, map_intCast, map_neg, map_one] at hneg
  have hj' : j ^ 42 = ↑(a ^ 21 : ℤ) := by
    rw [show 42 = 2 * 21 from rfl, pow_mul, hj, Int.cast_pow]
  have e := hpow j hj'
  rw [hid, Int.cast_pow, ← pow_mul, mul_comm 21, pow_mul, hneg,
    (show Odd 21 by decide).neg_one_pow, mul_neg_one] at e
  change φ j = -φ j at e
  have hz : φ j = 0 := (mul_eq_zero.mp (show 2 * φ j = 0 by
    rw [two_mul, ← eq_neg_iff_add_eq_zero]; exact e)).resolve_left ht
  have he := congrArg φ hj
  rw [map_pow, map_intCast, hz, zero_pow (by decide : 2 ≠ 0)] at he
  exact hne ha₀ he.symm

end RokickiConstant.FortyTwoNonresidue
