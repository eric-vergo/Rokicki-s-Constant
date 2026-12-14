/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.GapOutputTargets

/-! # Binary numerators of translated intervals -/

open Finset
namespace RokickiConstant.GapModel

theorem code_sum (a k : ℕ) (x : ℕ → ℕ) :
    ∑ n ∈ Ico a (a+k), term x n = (code k (fun i ↦ x (a+i)) : ℝ) / 2^(a+k) := by
  rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, code, Nat.cast_sum, Finset.sum_div]
  refine sum_congr rfl fun i hi ↦ ?_
  have hu := mem_range.mp hi
  rw [term, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  conv_rhs => rw [show a+k = (k-1-i)+(a+i+1) by omega, pow_add]
  field_simp

theorem code_last {a b : ℕ} (hab : a < b) (t : ℕ) :
    code (b-a) (fun i ↦ if a+i+1=b then t else 0) = t := by
  unfold code
  rw [sum_eq_single (b-a-1)]
  · simp [show a+(b-a-1)+1=b by omega]
  · intro i hi hne
    simp [show a+i+1 ≠ b by omega]
  · intro h
    exact (h (mem_range.mpr (by omega))).elim

theorem term_sum_add (x y : ℕ → ℕ) (a b : ℕ) :
    ∑ n ∈ Ico a b, term (fun i ↦ x i + y i) n =
      ∑ n ∈ Ico a b, term x n + ∑ n ∈ Ico a b, term y n := by
  simp only [term, Nat.cast_add, add_div, sum_add_distrib]

end RokickiConstant.GapModel
