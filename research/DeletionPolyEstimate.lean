/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.DeletionExactTargets

/-! # Uniform estimates on bounded-degree integer polynomials -/

open Finset Polynomial NumberField
namespace RokickiConstant.SparseDeletion

theorem evaluation_difference {e H : ℕ} {P : ℤ[X]} (hp : P.natDegree ≤ e)
    (hc : ∀ i, |P.coeff i| ≤ (H : ℤ)) {x y : ℝ} (hx : |x| ≤ 3) (hy : |y| ≤ 3) :
    |P.eval₂ (Int.castRingHom ℝ) x - P.eval₂ (Int.castRingHom ℝ) y| ≤
      (e+1 : ℝ) * (e : ℝ) * 3^e * H * |x-y| := by
  rw [eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hp), eval₂_eq_sum_range' _
    (Nat.lt_succ_of_le hp), ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (g := fun _ ↦ (H : ℝ) * (|x-y| * e * 3^e)) ?_).trans_eq ?_
  · intro i hi
    rw [← mul_sub, abs_mul]
    apply mul_le_mul _ _ (abs_nonneg _) (by positivity)
    · change |(P.coeff i : ℝ)| ≤ H
      exact_mod_cast hc i
    have hie : i ≤ e := Nat.le_of_lt_succ (mem_range.mp hi)
    refine (abs_pow_sub_pow_le x y i).trans ?_
    have h : max |x| |y| ≤ 3 := max_le hx hy
    exact mul_le_mul (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hie) (abs_nonneg _))
      ((pow_le_pow_left₀ (le_max_of_le_left (abs_nonneg x)) h _).trans
        (pow_le_pow_right₀ (by norm_num) (by omega)))
      (pow_nonneg (le_max_of_le_left (abs_nonneg x)) _) (by positivity)
  · rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_succ]
    ring

variable {K : Type} [Field K] [NumberField K] {e H s : ℕ} {P : ℤ[X]} {x : K}

omit [NumberField K] in
theorem integral_evaluation (hp : P.natDegree ≤ e) (hx : IsIntegral ℤ ((s : K)*x)) :
    IsIntegral ℤ ((s : K)^e * P.eval₂ (Int.castRingHom K) x) := by
  rw [eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hp), mul_sum]
  refine IsIntegral.sum _ (fun i hi ↦ ?_)
  have he : e - i + i = e := Nat.sub_add_cancel (Nat.le_of_lt_succ (mem_range.mp hi))
  convert ((isIntegral_intCast (P.coeff i)).mul
    (((isIntegral_natCast s).pow (e-i)).mul (hx.pow i))) using 1
  simp only [Int.coe_castRingHom, mul_pow, ← mul_assoc]
  rw [mul_assoc ((P.coeff i : ℤ) : K), ← pow_add, he]
  ring

theorem house_evaluation (hp : P.natDegree ≤ e) (hc : ∀ i, |P.coeff i| ≤ (H : ℤ))
    {C : ℝ} (hC : 1 ≤ C) (hx : house x ≤ C) :
    house (P.eval₂ (Int.castRingHom K) x) ≤ (e+1 : ℝ) * H * C^e := by
  rw [eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hp)]
  refine (house_sum_le_sum_house _ _).trans ?_
  refine (sum_le_sum (g := fun _ ↦ (H : ℝ) * C^e) ?_).trans_eq ?_
  · intro i hi
    refine (house_mul_le _ _).trans ?_
    simp only [Int.coe_castRingHom, house_intCast, house_pow]
    exact mul_le_mul (by exact_mod_cast hc i)
      ((pow_le_pow_left₀ (house_nonneg _) hx i).trans
        (pow_le_pow_right₀ hC (Nat.le_of_lt_succ (mem_range.mp hi))))
      (pow_nonneg (house_nonneg _) _) (by positivity)
  · rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_succ, mul_assoc]

end RokickiConstant.SparseDeletion
