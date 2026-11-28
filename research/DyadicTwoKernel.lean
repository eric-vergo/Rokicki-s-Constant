/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import Mathlib.FieldTheory.Galois.Abelian
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # The class of two at radix eight -/

namespace RokickiConstant.DyadicNonresidue

variable {K : Type*} [Field K] {ζ : K}

/-- The fourth power of a primitive eighth root is minus one. -/
private theorem fourth_eq_neg_one (hζ : IsPrimitiveRoot ζ 8) : ζ ^ 4 = -1 := by
  have h : (ζ ^ 4) ^ 2 = 1 := by simpa [← pow_mul] using hζ.pow_eq_one
  exact (sq_eq_one_iff.mp h).resolve_left (hζ.pow_ne_one_of_pos_of_lt (by decide) (by decide))

/-- The real cyclotomic expression giving a square root of two. -/
theorem square_add_inv_of_primitive_eighth_root (hζ : IsPrimitiveRoot ζ 8) :
    (ζ + ζ⁻¹) ^ 2 = 2 := by
  have hz := hζ.ne_zero (by decide)
  field_simp
  linear_combination fourth_eq_neg_one hζ

/-- The fourth power of two becomes an eighth power. -/
theorem exists_eighth_eq_two_fourth (hζ : IsPrimitiveRoot ζ 8) :
    ∃ a : K, a ^ 8 = 2 ^ 4 := by
  refine ⟨ζ + ζ⁻¹, ?_⟩
  rw [show 8 = 2 * 4 by decide, pow_mul, square_add_inv_of_primitive_eighth_root hζ]

/-- The square of two becomes an eighth power exactly when two has a fourth root. -/
theorem exists_eighth_eq_two_sq_iff (hζ : IsPrimitiveRoot ζ 8) :
    (∃ a : K, a ^ 8 = 2 ^ 2) ↔ ∃ a : K, a ^ 4 = 2 := by
  constructor
  · rintro ⟨a, ha⟩
    have hh : (a ^ 4) ^ 2 = (2 : K) ^ 2 := by simpa [← pow_mul] using ha
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with hp | hn
    · exact ⟨a, hp⟩
    · exact ⟨ζ * a, by rw [mul_pow, fourth_eq_neg_one hζ, hn]; ring⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, by rw [show 8 = 4 * 2 by decide, pow_mul, ha]⟩

open Polynomial

private noncomputable def twoQuartic : ℚ[X] := X ^ 4 - C 2

private theorem irreducible_twoQuartic : Irreducible twoQuartic := by
  let g : ℤ[X] := X ^ 4 - C 2
  have hm : g.Monic := monic_X_pow_sub_C _ (by decide)
  have hd : degree g = 4 := degree_X_pow_sub_C (by decide : 0 < 4) 2
  have hp : (Ideal.span {(2 : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by decide)).mpr (by norm_num; decide)
  have hg : Irreducible g := by
    apply irreducible_of_eisenstein_criterion hp
    · rw [hm.leadingCoeff, Ideal.mem_span_singleton]
      decide
    · intro n hn
      rw [hd] at hn
      have h : n < 4 := by exact_mod_cast hn
      interval_cases n <;> norm_num [g, coeff_X_pow, Ideal.mem_span_singleton]
    · rw [hd]; decide
    · norm_num [g, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    · exact hm.isPrimitive
  simpa [g, twoQuartic, show C (2 : ℚ) = (2 : ℚ[X]) from map_ofNat C 2] using
    (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hm.isPrimitive).mp hg

private theorem not_splits_twoQuartic_real : ¬ (twoQuartic.map (algebraMap ℚ ℝ)).Splits := by
  intro H
  let u := Real.sqrt 2
  have hu : u ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < u := Real.sqrt_pos.mpr (by norm_num)
  let q : ℝ[X] := X ^ 2 + C u
  have hfac : q ∣ twoQuartic.map (algebraMap ℚ ℝ) := by
    refine ⟨X ^ 2 - C u, ?_⟩
    simp [q, twoQuartic, add_mul, mul_sub]
    ring_nf
    simp [← C_pow, hu]
  have hs := H.of_dvd (Polynomial.map_ne_zero irreducible_twoQuartic.ne_zero) hfac
  have hq : q.degree ≠ 0 := by
    change (X ^ 2 + C u).degree ≠ 0
    rw [degree_X_pow_add_C (by decide : 0 < 2)]; decide
  obtain ⟨x, hx⟩ := hs.exists_eval_eq_zero hq
  simp [q] at hx
  nlinarith [sq_nonneg x]

set_option backward.isDefEq.respectTransparency false in
/-- No abelian Galois extension of the rationals contains a fourth root of two. -/
theorem fourth_ne_two_of_isAbelianGalois (K : Type*) [Field K] [Algebra ℚ K]
    [IsAbelianGalois ℚ K] (x : K) : x ^ 4 ≠ 2 := by
  intro hx
  let : Fact (Irreducible twoQuartic) := ⟨irreducible_twoQuartic⟩
  let h : AdjoinRoot twoQuartic →ₐ[ℚ] K :=
    AdjoinRoot.liftAlgHom twoQuartic (Algebra.ofId ..) x (by simp [twoQuartic, hx])
  let : IsAbelianGalois ℚ (AdjoinRoot twoQuartic) := IsAbelianGalois.of_algHom h
  have hm : twoQuartic.Monic := monic_X_pow_sub_C _ (by decide)
  have hs := Normal.splits (inferInstance : Normal ℚ (AdjoinRoot twoQuartic))
    (AdjoinRoot.root twoQuartic)
  rw [AdjoinRoot.minpoly_root irreducible_twoQuartic.ne_zero, hm.leadingCoeff] at hs
  let r := Real.sqrt (Real.sqrt 2)
  have hr : r ^ 4 = 2 := by
    rw [show 4 = 2 * 2 by decide, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num)]
  let emb : AdjoinRoot twoQuartic →ₐ[ℚ] ℝ :=
    AdjoinRoot.liftAlgHom twoQuartic (Algebra.ofId ..) r (by simp [twoQuartic, hr])
  apply not_splits_twoQuartic_real
  have he : emb.toRingHom.comp (AdjoinRoot.of twoQuartic) = algebraMap ℚ ℝ := emb.comp_algebraMap
  rw [← he]
  simpa [Polynomial.map_map] using hs.map emb.toRingHom

set_option backward.isDefEq.respectTransparency false in
/-- The unit class of two has exact order four modulo eighth powers in ℚ(ζ₈). -/
theorem orderOf_two_octic_powerClass :
    let K := CyclotomicField 8 ℚ
    let u : Kˣ := Units.mk0 2 (by norm_num)
    orderOf (QuotientGroup.mk' (powMonoidHom 8 : Kˣ →* Kˣ).range u) = 4 := by
  dsimp only
  let K := CyclotomicField 8 ℚ
  let : Algebra ℚ K := CyclotomicField.algebra 8 ℚ
  let : IsAbelianGalois ℚ K := IsCyclotomicExtension.isAbelianGalois {8} ℚ K
  let u : Kˣ := Units.mk0 2 (by norm_num)
  let φ := QuotientGroup.mk' (powMonoidHom 8 : Kˣ →* Kˣ).range
  have hζ := IsCyclotomicExtension.zeta_spec 8 ℚ K
  change orderOf (φ u) = 4
  apply orderOf_eq_prime_pow (p := 2) (n := 1)
  · intro h
    change (φ u) ^ 2 = 1 at h
    rw [← map_pow] at h
    obtain ⟨a, ha⟩ := (QuotientGroup.eq_one_iff (N := (powMonoidHom 8 : Kˣ →* Kˣ).range) _).mp h
    have he : (a : K) ^ 8 = 2 ^ 2 := congrArg Units.val ha
    obtain ⟨b, hb⟩ := (exists_eighth_eq_two_sq_iff hζ).mp ⟨_, he⟩
    exact fourth_ne_two_of_isAbelianGalois K b hb
  · change (φ u) ^ 4 = 1
    rw [← map_pow]
    apply (QuotientGroup.eq_one_iff (N := (powMonoidHom 8 : Kˣ →* Kˣ).range) _).mpr
    obtain ⟨a, ha⟩ := exists_eighth_eq_two_fourth hζ
    have hn : a ≠ 0 := by rintro rfl; norm_num at ha
    exact ⟨Units.mk0 a hn, Units.ext ha⟩

end RokickiConstant.DyadicNonresidue
