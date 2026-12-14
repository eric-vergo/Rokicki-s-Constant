/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.DeletionPolyEstimate

/-! # Separation from algebraic approximants using the integer norm -/

open Polynomial NumberField
namespace RokickiConstant.SparseDeletion

theorem norm_separation {K : Type} [Field K] [NumberField K] (σ : K →+* ℝ)
    {e H s d : ℕ} {P : ℤ[X]} {x : K}
    (hd : 0 < d) (hr : Module.finrank ℚ K = d) (hs : 0 < s)
    (hp : P.natDegree ≤ e) (hc : ∀ i, |P.coeff i| ≤ (H : ℤ))
    (hi : IsIntegral ℤ ((s : K)*x)) {A : ℝ} (hA : 1 ≤ A) (hx : house x ≤ A)
    (hn : P.eval₂ (Int.castRingHom ℝ) (σ x) ≠ 0) :
    1 ≤ (s : ℝ)^(e*d) * ((e+1 : ℝ)*A^e)^(d-1) *
      (H : ℝ)^(d-1) * |P.eval₂ (Int.castRingHom ℝ) (σ x)| := by
  have he : σ (P.eval₂ (Int.castRingHom K) x) = P.eval₂ (Int.castRingHom ℝ) (σ x) := by
    simp [eval₂_eq_sum_range]
  have hz : (s : K)^e * P.eval₂ (Int.castRingHom K) x ≠ 0 := by
    intro h
    apply hn
    have hu := congrArg σ h
    rw [map_mul, map_pow, map_natCast, he, map_zero] at hu
    exact (mul_eq_zero.mp hu).resolve_left (by positivity)
  have hl := house_lower σ (integral_evaluation hp hi) hz
  have hm := house_nat_mul (P.eval₂ (Int.castRingHom K) x) (s^e)
  rw [Nat.cast_pow, Nat.cast_pow] at hm
  rw [map_mul, map_pow, map_natCast, he, abs_mul, abs_of_pos (by positivity), hm, hr] at hl
  refine hl.trans ?_
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg (by positivity) (house_nonneg _))
      (mul_le_mul_of_nonneg_left (house_evaluation hp hc hA hx) (by positivity)) (d-1))
    (by positivity)).trans_eq ?_
  rw [pow_mul, show ((s : ℝ)^e)^d = (s : ℝ)^e * ((s : ℝ)^e)^(d-1) by
    rw [← pow_succ', Nat.sub_add_cancel hd]]
  simp only [mul_pow]
  ring

end RokickiConstant.SparseDeletion
