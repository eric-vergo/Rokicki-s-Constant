/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PolynomialHeightCertificate
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.ZMod.Basic

/-! # Reduction of polynomial-height certificates to finite integer equalities -/

open Finset Matrix

namespace RokickiConstant.Height

/-- Numerator of the worst interval residual in a fixed-point power coordinate. -/
def coordinateResidual (q a : ℤ) (l u T : ℕ) : ℤ :=
  max |q * l - a * T| |q * u - a * T|

/-- An inverse after reduction modulo two certifies a nonzero integer determinant. -/
theorem det_ne_zero_of_inverse_mod_two {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (B : Matrix (Fin n) (Fin n) (ZMod 2))
    (h : B * (Int.castRingHom (ZMod 2)).mapMatrix A = 1) : A.det ≠ 0 := by
  intro ha
  have hd := congrArg Matrix.det h
  rw [Matrix.det_mul, ← RingHom.map_det, ha, map_zero, mul_zero, Matrix.det_one] at hd
  exact zero_ne_one hd

/-- Integer endpoint checks and a nonzero determinant suffice to verify a finite
height certificate on an entire nonnegative rational interval. -/
theorem excludesHeight_of_integer_checks {d H L U S T : ℕ} (hS : 0 < S) (hT : 0 < T)
    (l u : Fin (d+1) → ℕ) (A : Matrix (Fin (d+1)) (Fin (d+1)) ℤ)
    (hdet : A.det ≠ 0) (hq : ∀ i, 0 ≤ A i 0)
    (hl : ∀ j, l j * S ^ j.val ≤ L ^ j.val * T)
    (hu : ∀ j, U ^ j.val * T ≤ u j * S ^ j.val)
    (herr : ∀ i, (H : ℤ) * ∑ j, coordinateResidual (A i 0) (A i j) (l j) (u j) T < T)
    {x : ℝ} (hxlo : (L : ℝ) / S ≤ x) (hxhi : x ≤ (U : ℝ) / S) : ExcludesHeight x d H := by
  have hs : (0:ℝ) < S := by exact_mod_cast hS
  have ht : (0:ℝ) < T := by exact_mod_cast hT
  have hx : 0 ≤ x := (by positivity : 0 ≤ (L:ℝ)/S).trans hxlo
  apply rowCertificateLaw_proof x d H A hdet
  intro i
  have hterm (j : Fin (d+1)) :
      |(A i 0 : ℝ)*x^j.val - A i j| ≤
        (coordinateResidual (A i 0) (A i j) (l j) (u j) T : ℝ)/T := by
    have hlo : (l j : ℝ)/T ≤ x^j.val := by
      apply le_trans _ (pow_le_pow_left₀ (by positivity) hxlo j.val)
      rw [div_pow, div_le_div_iff₀ ht (pow_pos hs _)]
      exact_mod_cast hl j
    have hhi : x^j.val ≤ (u j : ℝ)/T := by
      apply (pow_le_pow_left₀ hx hxhi j.val).trans
      rw [div_pow, div_le_div_iff₀ (pow_pos hs _) ht]
      exact_mod_cast hu j
    have hq' : 0 ≤ (A i 0 : ℝ) := by exact_mod_cast hq i
    let E := coordinateResidual (A i 0) (A i j) (l j) (u j) T
    have he₁ : -E ≤ A i 0 * l j - A i j * T :=
      (neg_le_neg (le_max_left _ _)).trans (neg_abs_le _)
    have he₂ : A i 0 * u j - A i j * T ≤ E :=
      (le_abs_self _).trans (le_max_right _ _)
    have he₁' : -(E:ℝ) ≤ (A i 0:ℝ)*l j - (A i j:ℝ)*T := by exact_mod_cast he₁
    have he₂' : (A i 0:ℝ)*u j - (A i j:ℝ)*T ≤ E := by exact_mod_cast he₂
    apply (le_div_iff₀ ht).mpr
    rw [← abs_of_pos ht, ← abs_mul, abs_le]
    change -(E:ℝ) ≤ _ ∧ _ ≤ (E:ℝ)
    constructor
    · linarith only [he₁',mul_le_mul_of_nonneg_left ((div_le_iff₀ ht).mp hlo) hq']
    · linarith only [he₂',mul_le_mul_of_nonneg_left ((le_div_iff₀ ht).mp hhi) hq']
  have hsum := sum_le_sum (s := univ) (fun j _ ↦ hterm j)
  rw [← sum_div] at hsum
  apply (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg H)).trans_lt
  rw [← mul_div_assoc, div_lt_one ht]
  exact_mod_cast herr i

#print axioms excludesHeight_of_integer_checks

end RokickiConstant.Height
