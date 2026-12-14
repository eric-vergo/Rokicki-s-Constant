/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.DeletionIntegralForm

/-! # Multiplication by dyadic factors and construction of constant forms -/

open Polynomial
namespace RokickiConstant.SparseDeletion

variable {α : ℝ} {e : ℕ → ℕ} {x y : ℕ → ℝ}

theorem integralForm.rat (α : ℝ) (e : ℕ → ℕ) (a : ℚ) :
    integralForm α e (fun _ ↦ (a : ℝ)) := by
  refine ⟨a.den, 0, a.num.natAbs, 0, a.den_pos, fun n ↦ ⟨C a.num, by simp, ?_, ?_⟩⟩
  · intro i
    rw [coeff_C, zero_mul, pow_zero, mul_one, Nat.cast_mul, Nat.cast_natAbs]
    split
    · have hp : 1 ≤ a.den ^ 2 := one_le_pow₀ (show 1 ≤ a.den from a.den_pos)
      exact le_mul_of_one_le_right (abs_nonneg _) (by exact_mod_cast hp)
    · rw [abs_zero]
      positivity
  · rw [eval₂_C, zero_mul, pow_zero, mul_one, Rat.cast_def]
    have hp : (a.den : ℝ) ≠ 0 := by exact_mod_cast a.den_ne_zero
    simp only [Int.coe_castRingHom]
    field_simp

theorem integralForm.dyadic_mul (hx : integralForm α e x)
    (hg : ∀ n, ∃ z : ℤ, (2 : ℝ) ^ e n * y n = z)
    (hb : ∀ n, |y n| ≤ 2 ^ e n) : integralForm α e (fun n ↦ x n * y n) := by
  obtain ⟨b, d, M, r, h, hx⟩ := hx
  refine ⟨b, d+1, M, r, h, fun n ↦ ?_⟩
  obtain ⟨P, hp, hp', hpx⟩ := hx n
  obtain ⟨z, hz⟩ := hg n
  refine ⟨C z * P, (natDegree_C_mul_le _ _).trans hp, ?_, ?_⟩
  · intro i
    have ht : |(z : ℝ)| ≤ (2 ^ e n : ℝ)^2 := by
      rw [← hz, abs_mul, abs_of_pos (by positivity), sq]
      exact mul_le_mul_of_nonneg_left (hb n) (by positivity)
    have hu : |z| ≤ (2 ^ e n : ℤ)^2 := by exact_mod_cast ht
    rw [coeff_C_mul, abs_mul]
    refine (mul_le_mul hu (hp' i) (abs_nonneg _) (by positivity)).trans_eq ?_
    rw [add_mul, one_mul, pow_add]
    push_cast
    ring
  · rw [eval₂_mul, eval₂_C, hpx, add_mul, one_mul, pow_add]
    simp only [Int.coe_castRingHom, ← hz]
    push_cast
    ring

end RokickiConstant.SparseDeletion
