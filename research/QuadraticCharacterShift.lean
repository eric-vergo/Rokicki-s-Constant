/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic

/-! # Exact second moments for short shifts of a quadratic character -/

open Finset
namespace RokickiConstant.QuadraticCharacterShift

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Distinct translates of a nontrivial quadratic character have correlation minus one. -/
theorem sum_mul_shift (hF : ringChar F ≠ 2) {a b : F} (hab : a ≠ b) :
    ∑ x : F, quadraticChar F (x+a) * quadraticChar F (x+b) = -1 := by
  let c := a-b
  let e : F ≃ F := (((Equiv.addRight b).trans (show F ≃ F from ⟨Inv.inv, Inv.inv, inv_inv, inv_inv⟩)).trans
    (Equiv.mulLeft₀ c (sub_ne_zero.mpr hab))).trans (Equiv.addLeft 1)
  have he (x : F) : e x = 1 + c * (x+b)⁻¹ := rfl
  have point (x : F) : quadraticChar F (x+a) * quadraticChar F (x+b) =
      quadraticChar F (e x) - (if x = -b then 1 else 0) := by
    by_cases hx : x = -b
    · simp [hx, he]
    · have h : x+b ≠ 0 := by intro h; exact hx (eq_neg_of_add_eq_zero_left h)
      rw [ite_eq_right hx, sub_zero, he]
      have eqn : (x+a) = (1+c*(x+b)⁻¹)*(x+b) := by dsimp [c]; field_simp; ring
      conv_lhs => rw [eqn, map_mul, mul_assoc, ← sq, quadraticChar_sq_one h, mul_one]
  simp_rw [point]
  rw [sum_sub_distrib, e.sum_comp, quadraticChar_sum_zero hF]
  simp

/-- Exact energy over all field translates of any finite family of shifts. -/
theorem sum_shift_sq (hF : ringChar F ≠ 2) (A : Finset F) :
    ∑ x : F, (∑ a ∈ A, quadraticChar F (x+a))^2 = A.card*(Fintype.card F - (A.card : ℤ)) := by
  have diag (a : F) : ∑ x : F, quadraticChar F (x+a)^2 = (Fintype.card F : ℤ)-1 := by
    have hp (x : F) : quadraticChar F (x+a)^2 = 1 - (if x = -a then 1 else 0) := by
      by_cases hx : x = -a
      · simp [hx]
      · rw [ite_eq_right hx, sub_zero, quadraticChar_sq_one (show x+a ≠ 0 by
          intro h; exact hx (eq_neg_of_add_eq_zero_left h))]
    simp_rw [hp]
    simp [sum_sub_distrib]
  have hc (a b : F) : ∑ x : F, quadraticChar F (x+a)*quadraticChar F (x+b) =
      (if b = a then (Fintype.card F : ℤ) else 0)-1 := by
    by_cases h : a = b
    · subst b; simpa [← sq] using diag a
    · simpa [Ne.symm h] using sum_mul_shift hF h
  simp only [sq, sum_mul, mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ a ∈ A, ∑ b ∈ A, ((if b = a then (Fintype.card F : ℤ) else 0)-1) := by
      apply sum_congr rfl
      intro a _
      rw [sum_comm]
      simp_rw [hc]
      simp [eq_comm]
    _ = _ := by simp [sum_sub_distrib, sum_ite_eq', mul_sub]

end RokickiConstant.QuadraticCharacterShift
#print axioms RokickiConstant.QuadraticCharacterShift.sum_shift_sq
