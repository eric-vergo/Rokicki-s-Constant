/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapPhaseCollisionTargets

/-! # A translated triangular weight on the nonnegative integers -/

open Finset Real
namespace RokickiConstant.GapCarry

private noncomputable def tent (x : ℝ) (j : ℕ) := max (3*x - 2*j) 0

/-- Shift the low end of the weight past the sparsely occupied initial bins. -/
noncomputable def shiftedTent (x : ℝ) (z j : ℕ) : ℝ :=
  if z ≤ j then tent x (j-z) else 0

private theorem tent_difference (x : ℝ) (j : ℕ) :
    6 * (tent x (j+1))^2 ≤ (tent x j)^3 - (tent x (j+1))^3 := by
  unfold tent
  push_cast
  by_cases he : 0 ≤ 3*x - 2*((j:ℝ)+1)
  · rw [max_eq_left he,max_eq_left (by linarith : 0 ≤ 3*x - 2*j)]
    linarith
  · rw [max_eq_right (not_le.mp he).le]
    simp

private theorem tent_squares (S : Finset ℕ) {x : ℝ} (hx : 0 < x) :
    ∑ j ∈ S, tent x j ^ 2 ≤ 9*x^2+9*x^3/2 := by
  let n := S.sup id
  have hs : S ⊆ range (n+1) := fun j hj ↦
    mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hj))
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ ↦ sq_nonneg _)).trans ?_
  rw [Finset.sum_range_succ']
  have ht := sum_le_sum (s := range n) fun j _ ↦ tent_difference x j
  rw [← mul_sum,sum_range_sub'] at ht
  have ha : tent x 0 = 3*x := by simp [tent,le_of_lt hx]
  rw [ha] at ht ⊢
  linarith [pow_nonneg (show 0 ≤ tent x n by unfold tent; exact le_max_right _ _) 3]

theorem shiftedTent_squares (S : Finset ℕ) (z : ℕ) {x : ℝ} (hx : 0 < x) :
    ∑ j ∈ S, shiftedTent x z j ^ 2 ≤ 9*x^2+9*x^3/2 := by
  let T := S.filter fun j ↦ z ≤ j
  have hu : Set.InjOn (fun j ↦ j-z) T := by
    intro i hi j hj he
    have := (mem_filter.mp hi).2
    have := (mem_filter.mp hj).2
    change i-z=j-z at he
    omega
  refine le_trans ?_ (tent_squares (T.image fun j ↦ j-z) hx)
  rw [sum_image hu]
  unfold T
  rw [sum_filter]
  exact sum_le_sum fun j _ ↦ by unfold shiftedTent; split <;> simp_all

theorem shiftedTent_lower (z : ℕ) {y : ℝ} (hy : 0 ≤ y) (x : ℝ) :
    3*x + 2*z - y - (if y ≤ 2*z then 3*x+2*z else 0) ≤
      shiftedTent x z (⌊y⌋₊ / 2) := by
  unfold shiftedTent
  split_ifs
  · exact le_trans (by linarith) (show 0 ≤ tent x (⌊y⌋₊ / 2-z) from le_max_right _ _)
  · linarith
  · apply le_trans _ (le_max_left _ _)
    rw [Nat.cast_sub (by assumption : z ≤ ⌊y⌋₊ / 2)]
    have hp : 2*((⌊y⌋₊/2:ℕ):ℝ) ≤ ⌊y⌋₊ := by
      exact_mod_cast (show 2*(⌊y⌋₊/2) ≤ ⌊y⌋₊ by omega)
    linarith [Nat.floor_le hy]
  · have hu : 2*z ≤ ⌊y⌋₊ := Nat.le_floor (by push_cast; linarith)
    omega

end RokickiConstant.GapCarry
