/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.GapEditTargets

/-! # The total cost of an edit grows at most logarithmically with its size -/

open Finset
namespace RokickiConstant.GapCarry

theorem circle_add (x y : ℝ) : circleDist (x+y) ≤ circleDist x + circleDist y := by
  refine (round_le (x+y) (round x + round y)).trans ?_
  rw [Int.cast_add, show x+y-((round x : ℝ)+round y) = (x-round x)+(y-round y) by ring]
  exact abs_add_le _ _

theorem circle_neg (x : ℝ) : circleDist (-x) = circleDist x := by
  have h (z : ℝ) : circleDist (-z) ≤ circleDist z := by
    refine (round_le (-z) (-round z)).trans_eq ?_
    rw [Int.cast_neg, neg_sub_neg, abs_sub_comm]
    rfl
  exact le_antisymm (h x) (by simpa using h (-x))

theorem circle_sub (x y : ℝ) :
    |circleDist x - circleDist y| ≤ circleDist (x-y) := by
  rw [abs_le]
  have h := circle_add (x-y) y
  have h' := circle_add (-(x-y)) x
  rw [sub_add_cancel] at h
  rw [circle_neg, neg_sub, sub_add_cancel] at h'
  constructor <;> linarith

theorem circle_sum (f : ℕ → ℝ) (L : ℕ) :
    circleDist (∑ j ∈ range L, f j) ≤ ∑ j ∈ range L, circleDist (f j) := by
  induction L with
  | zero => simp [circleDist]
  | succ L ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    exact (circle_add _ _).trans (by gcongr)

noncomputable def charge (x : ℝ) (j : ℕ) : ℝ := circleDist (x / 2^(j+1))

theorem charge_crude (x : ℝ) (L : ℕ) : ∑ j ∈ range L, charge x j ≤ (L : ℝ)/2 := by
  exact (sum_le_sum (fun j _ ↦ abs_sub_round (x / 2^(j+1)))).trans_eq (by simp; ring)

theorem charge_tail {x : ℝ} {K : ℕ} (hx : |x| ≤ 2^K) (t : ℕ) :
    ∑ j ∈ range t, charge x (K+j) ≤ 1 - 1/2^t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hj : charge x (K+t) ≤ 1/2^(t+1) := by
      refine (round_le _ 0).trans ?_
      rw [Int.cast_zero, sub_zero, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^(K+t+1)),
        add_assoc, pow_add, div_mul_eq_div_div]
      exact div_le_div_of_nonneg_right ((div_le_one (by positivity)).mpr hx) (by positivity)
    rw [Finset.sum_range_succ]
    refine (add_le_add ih hj).trans_eq ?_
    rw [pow_succ]
    field_simp
    ring

theorem charge_bound {x : ℝ} {K : ℕ} (hx : |x| ≤ 2^K) (L : ℕ) :
    ∑ j ∈ range L, charge x j ≤ min ((L : ℝ)/2) ((K : ℝ)/2 + 1) := by
  refine le_min (charge_crude x L) ?_
  rcases le_total L K with h|h
  · have hl : (L : ℝ) ≤ K := by exact_mod_cast h
    linarith [charge_crude x L]
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [sum_range_add]
  exact add_le_add (charge_crude x K) ((charge_tail hx t).trans (by simp))

end RokickiConstant.GapCarry
