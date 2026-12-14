/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.DeletionMahlerTargets

/-! # Integer polynomials of bounded degree after clearing dyadic denominators -/

open Polynomial
namespace RokickiConstant.SparseDeletion

variable {α : ℝ} {e : ℕ → ℕ} {x y : ℕ → ℝ}

/-- Each scaled term is an integer polynomial in α. The degree is uniform
and the coefficient height grows at most quadratically in the scaling. -/
def integralForm (α : ℝ) (e : ℕ → ℕ) (x : ℕ → ℝ) : Prop :=
  ∃ b d M r : ℕ, 0 < b ∧ ∀ n,
    let s := b * 2 ^ (d * e n)
    ∃ P : ℤ[X], P.natDegree ≤ r ∧ (∀ i, |P.coeff i| ≤ ((M * s^2 : ℕ) : ℤ)) ∧
      P.eval₂ (Int.castRingHom ℝ) α = s * x n

theorem integralForm.add (hx : integralForm α e x) (hy : integralForm α e y) :
    integralForm α e (fun n ↦ x n + y n) := by
  obtain ⟨b, d, M, r, hb, hx⟩ := hx
  obtain ⟨c, f, N, u, hc, hy⟩ := hy
  refine ⟨b*c, d+f, M+N, max r u, by positivity, fun n ↦ ?_⟩
  let s := b * 2 ^ (d * e n)
  let t := c * 2 ^ (f * e n)
  have hs : 1 ≤ (s : ℤ) := by exact_mod_cast show 0 < s by unfold s; positivity
  have ht : 1 ≤ (t : ℤ) := by exact_mod_cast show 0 < t by unfold t; positivity
  have he : b * c * 2 ^ ((d + f) * e n) = s*t := by
    unfold s t
    rw [add_mul, pow_add]
    ring
  obtain ⟨P, hp, hp', hpx⟩ := hx n
  obtain ⟨Q, hq, hq', hqy⟩ := hy n
  rw [he]
  refine ⟨C (t : ℤ) * P + C (s : ℤ) * Q,
    natDegree_add_le _ _ |>.trans (max_le_max (natDegree_C_mul_le _ _ |>.trans hp)
      (natDegree_C_mul_le _ _ |>.trans hq)), fun i ↦ ?_, ?_⟩
  · rw [coeff_add, coeff_C_mul, coeff_C_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (Int.natCast_nonneg _),
      abs_of_nonneg (Int.natCast_nonneg _)]
    refine (add_le_add
      (mul_le_mul (le_self_pow₀ ht (show (2 : ℕ) ≠ 0 by decide)) (hp' i)
        (abs_nonneg _) (by positivity))
      (mul_le_mul (le_self_pow₀ hs (show (2 : ℕ) ≠ 0 by decide)) (hq' i)
        (abs_nonneg _) (by positivity))).trans_eq ?_
    unfold s t
    push_cast
    ring
  · rw [eval₂_add, eval₂_mul, eval₂_mul, eval₂_C, eval₂_C, hpx, hqy]
    unfold s t
    simp only [Int.coe_castRingHom, Int.cast_natCast]
    push_cast
    ring

theorem integralForm.mul_input (hx : integralForm α e x) :
    integralForm α e (fun n ↦ x n * α) := by
  obtain ⟨b, d, M, r, hb, hx⟩ := hx
  refine ⟨b, d, M, r+1, hb, fun n ↦ ?_⟩
  obtain ⟨P, hp, hp', hpx⟩ := hx n
  refine ⟨P * X, natDegree_mul_le_of_le hp (by simp), ?_, ?_⟩
  · rintro (_ | i)
    · simp; positivity
    · simpa using hp' i
  · rw [eval₂_mul, eval₂_X, hpx, mul_assoc]

end RokickiConstant.SparseDeletion
