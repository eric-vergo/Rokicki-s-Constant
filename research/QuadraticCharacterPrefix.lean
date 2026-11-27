/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.QuadraticCharacterShift
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Real.Sqrt

/-! # Cancellation in prefixes longer than the square root of the prime modulus -/

open Finset
namespace RokickiConstant.QuadraticCharacterShift

/-- Upper bound for a rectangular sum of the quadratic character over two subsets. -/
theorem rectangle_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (A B : Finset F) :
    ((∑ x ∈ B, ∑ a ∈ A, quadraticChar F (x+a) : ℤ) : ℝ) ≤
      Real.sqrt (B.card * (A.card : ℝ) * Fintype.card F) := by
  have h := sq_sum_le_card_mul_sum_sq (s := B) (f := fun x ↦ ∑ a ∈ A, quadraticChar F (x+a))
  have hb : ∑ x ∈ B, (∑ a ∈ A, quadraticChar F (x+a))^2 ≤
      ∑ x : F, (∑ a ∈ A, quadraticChar F (x+a))^2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ sq_nonneg _
  rw [sum_shift_sq hF] at hb
  apply Real.le_sqrt_of_sq_le
  have hbound : (B.card : ℤ)*(A.card*(Fintype.card F-(A.card : ℤ))) ≤
      (B.card : ℤ)*(A.card:ℤ)*Fintype.card F := by
    have hn := mul_nonneg (Nat.cast_nonneg B.card : (0:ℤ) ≤ _) (sq_nonneg (A.card : ℤ))
    nlinarith only [hn]
  exact_mod_cast h.trans ((mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)).trans hbound)


variable {p : ℕ} [Fact p.Prime]

private noncomputable def prefixSet (p n : ℕ) := (range n).image fun i : ℕ ↦ (i : ZMod p)

private theorem prefixInj {n : ℕ} (hn : n ≤ p) :
    Set.InjOn (fun i : ℕ ↦ (i : ZMod p)) (range n : Finset ℕ) := by
  intro i hi j hj he
  have hi' : i < p := lt_of_lt_of_le (mem_range.mp hi) hn
  have hj' : j < p := lt_of_lt_of_le (mem_range.mp hj) hn
  simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt hj'] using congrArg ZMod.val he

/-- The genuine prime-modulus character sum over j = 0,...,n−1. -/
noncomputable def prefixSum (p n : ℕ) [Fact p.Prime] : ℤ :=
  ∑ j ∈ range n, quadraticChar (ZMod p) (j : ZMod p)

/-- Averaging the first H translates bounds a character prefix uniformly in n and H. -/
theorem prefix_mul_le {n H : ℕ} (hp : p ≠ 2) (hn : n ≤ p) (hH : H ≤ p) :
    H*(prefixSum p n : ℝ) ≤ H*(H : ℝ) + Real.sqrt (n*(H : ℝ)*p) := by
  let f (j : ℕ) := quadraticChar (ZMod p) (j : ZMod p)
  have hb (j : ℕ) : -1 ≤ f j ∧ f j ≤ 1 := by
    by_cases hz : (j : ZMod p) = 0
    · simp [f,hz]
    · rcases quadraticChar_dichotomy hz with h|h <;> rw [show f j = _ from h] <;> decide
  have hh (a : ℕ) : prefixSum p n ≤ ∑ j ∈ range n, f (a+j) + 2*a := by
    have eqn := (sum_range_add f a n).symm.trans (by rw [Nat.add_comm a n, sum_range_add f n a])
    have h₁ : ∑ j ∈ range a, f j ≤ (a : ℤ) := by
      simpa using sum_le_sum (s := range a) (fun j _ ↦ (hb j).2)
    have h₂ : -(a:ℤ) ≤ ∑ j ∈ range a, f (n+j) := by
      simpa using sum_le_sum (s := range a) (fun j _ ↦ (hb (n+j)).1)
    change ∑ j ∈ range n, f j ≤ _
    linarith
  have hm := sum_le_sum (s := range H) (fun a _ ↦ hh a)
  have tid : (∑ a ∈ range H, (2*(a:ℤ))) ≤ H*(H : ℤ) := by
    clear hm hH
    induction H with
    | zero => simp
    | succ H ih => rw [sum_range_succ]; push_cast; nlinarith
  simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at hm
  rw [sum_comm] at hm
  have hc (m : ℕ) (hm : m ≤ p) : (prefixSet p m).card = m := by
    rw [prefixSet, card_image_of_injOn (prefixInj hm),card_range]
  have hr := rectangle_le (F := ZMod p) (by rwa [ZMod.ringChar_zmod_n]) (prefixSet p H) (prefixSet p n)
  rw [hc H hH, hc n hn, ZMod.card] at hr
  simp only [prefixSet, sum_image (prefixInj hn), sum_image (prefixInj hH)] at hr
  have eqn (j a : ℕ) : quadraticChar (ZMod p) ((j:ZMod p)+a) = f (a+j) := by
    simp only [f,Nat.cast_add,add_comm]
  simp_rw [eqn] at hr
  have ht : (H:ℤ)*prefixSum p n ≤ H*(H:ℤ) + ∑ j ∈ range n, ∑ a ∈ range H, f (a+j) := by linarith
  exact (show (H:ℝ)*(prefixSum p n : ℝ) ≤ H*(H:ℝ) +
    ((∑ j ∈ range n, ∑ a ∈ range H, f (a+j) : ℤ) : ℝ) by exact_mod_cast ht).trans
      (add_le_add_right hr _)

end RokickiConstant.QuadraticCharacterShift
#print axioms RokickiConstant.QuadraticCharacterShift.prefix_mul_le
