/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PrimeCoefficientMahler
import research.MahlerWeightAffine

/-! # Linear independence of the dilations of the full odd-prime series -/

open PowerSeries
open scoped LaurentSeries RatFunc
namespace RokickiConstant.PrimeCoefficient

private theorem map_dilate (b : ℕ) (hb : 2 ≤ b) (T : Type*) [Field T] (i : Option ℕ) :
      map (Int.castRingHom T) (i.elim 1 (fun j ↦
        expand (b ^ j) (pow_ne_zero _ (by omega)) (normalized ℤ))) = i.elim 1
        (fun j ↦ expand (b ^ j) (pow_ne_zero _ (by omega)) (normalized T)) := by
    cases i with
    | none => simp
    | some j =>
      simp only [Option.elim_some, map_expand]
      congr 1
      ext n
      simp only [normalized, coeff_map, coeff_mk, map_natCast]

private theorem normalized_independent {b p : ℕ} [Fact p.Prime] (hb : 2 ≤ b) (hpb : p ∣ b)
    (h : ShiuHypothesis (2 * p)) (K : Type*) [Field K] [CharZero K] :
    LinearIndependent (RatFunc K) (fun i : Option ℕ ↦
      ((i.elim 1 (fun j ↦ expand (b ^ j) (pow_ne_zero _ (by omega)) (normalized K)) :
        PowerSeries K) : LaurentSeries K)) := by
  let V (i : Option ℕ) := i.elim 1
    (fun j ↦ expand (b ^ j) (pow_ne_zero _ (by omega)) (normalized ℤ))
  have hz := linearIndependent_dilates_zmod hb hpb (not_fg_normalized hb h)
  have hl := linearIndependent_ratFunc_of_zmod p K V (by simpa only [V,map_dilate b hb] using hz)
  simpa only [V,map_dilate b hb] using hl

/-- A dilation of the constant-one coefficient series represents a rational function. -/
theorem geometric_dilate {K : Type*} [Field K] (d : ℕ) (hd : d ≠ 0) :
    ((expand d hd (mk (fun _ ↦ (1 : K))) : PowerSeries K) : LaurentSeries K) =
      algebraMap (RatFunc K) (LaurentSeries K) (1 / (1 - RatFunc.X ^ d)) := by
  have he := congrArg (expand d hd) (mk_one_mul_one_sub_eq_one K)
  simp only [map_mul, map_sub, map_one, expand_X] at he
  have hl := congrArg (HahnSeries.ofPowerSeries ℤ K) he
  simp only [map_mul, map_sub, map_one, map_pow, HahnSeries.ofPowerSeries_X] at hl
  rw [map_div₀, map_sub, map_one, map_pow, RatFunc.coe_X]
  apply (eq_div_iff ?_).mpr hl
  intro h
  rw [h,mul_zero] at hl
  exact zero_ne_one hl

/-- One and all iterated radix dilations of the unshifted odd-prime generating
series are jointly independent over K(X). Only the indicated prime-run input is needed. -/
theorem independent_series {b p : ℕ} [Fact p.Prime] (hb : 2 ≤ b) (hpb : p ∣ b)
    (h : ShiuHypothesis (2 * p)) (K : Type*) [Field K] [CharZero K] :
    LinearIndependent (RatFunc K) (fun i : Option ℕ ↦
      ((i.elim 1 (fun j ↦ expand (b ^ j) (pow_ne_zero _ (by omega)) (series K)) :
        PowerSeries K) : LaurentSeries K)) := by
  let v (j : ℕ) := ((expand (b ^ j) (pow_ne_zero _ (by omega)) (normalized K) :
    PowerSeries K) : LaurentSeries K)
  have hi : LinearIndependent (RatFunc K) (fun i : Option ℕ ↦ i.elim (1 : LaurentSeries K) v) := by
    convert normalized_independent hb hpb h K using 1
    funext i
    cases i <;> simp [v]
  have hh := independent_option_affine hi (by norm_num : (2 : RatFunc K) ≠ 0)
    (fun j ↦ 1 / (1 - RatFunc.X ^ (b ^ j)))
  convert hh using 1
  funext i
  cases i with
  | none => simp
  | some j =>
    simp only [Option.elim_some, series_eq, map_add, map_mul, map_ofNat,
      Algebra.smul_def, mul_one, geometric_dilate, v]

end RokickiConstant.PrimeCoefficient
