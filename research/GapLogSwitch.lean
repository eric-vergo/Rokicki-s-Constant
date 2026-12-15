/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapLogScaleTargets

/-! # Switch neighborhoods and the positive representative at the wrap point -/

open Finset
namespace RokickiConstant.GapCarry

private theorem shift_flag (P : ℕ → Prop) (N : ℕ) :
    ∑ n ∈ Ico N (2*N), flag (P (n+1)) ≤ (∑ n ∈ Ico N (2*N), flag (P n)) + 1 := by
  let f n := flag (P n)
  have ht : ∑ n ∈ Ico N (2*N), (f (n+1) - f n) = f (2*N) - f N := by
    rw [sum_Ico_eq_sub _ (by omega), sum_range_sub, sum_range_sub, sub_sub_sub_cancel_right]
  rw [sum_sub_distrib] at ht
  unfold f at ht
  linarith [(flag_bounds (P N)).1, (flag_bounds (P (2*N))).2]

theorem large_dist_count (b N j : ℕ) :
    ∑ n ∈ Ico N (2*N), flag (1 / 2^j < distAt b n) ≤ j * ((switches b N:ℝ)+1) := by
  induction j with
  | zero =>
    have h n : distAt b n ≤ 1 := by
      linarith [(distAt_bounds b n).2]
    simp [flag, h]
  | succ j ih =>
    have h (n) : flag (1 / 2^(j+1) < distAt b n) ≤ flag (switch b n) +
        flag (1 / 2^j < distAt b (n+1)) := by
      by_cases hs : switch b n
      · rw [show flag (switch b n) = 1 by simp [flag, hs]]
        exact (flag_bounds _).2.trans (le_add_of_nonneg_right (flag_bounds _).1)
      rw [dist_doubles hs, show flag (switch b n) = 0 by simp [flag, hs], zero_add]
      have he : 1 / 2^(j+1) < distAt b n ↔ 1 / 2^j < 2 * distAt b n := by
        rw [pow_succ, div_mul_eq_div_div, div_lt_iff₀ (by norm_num), mul_comm (distAt b n)]
      rw [he]
    refine (sum_le_sum fun n _ ↦ h n).trans ?_
    rw [sum_add_distrib, ← switches_sum, Nat.cast_succ]
    have ht := shift_flag (fun n ↦ 1 / 2^j < distAt b n) N
    linarith only [ht, ih]

private theorem cell_bounds (b n L : ℕ) : 0 < cell b n L ∧ cell b n L ≤ 1 := by
  obtain ⟨h₁,h₂⟩ := residue_bounds b n L
  exact ⟨div_pos h₁ (by positivity), (div_le_one (by positivity)).mpr h₂⟩

theorem cell_le_of_near {b n L : ℕ} {η : ℝ}
    (hd : distAt b n ≤ η) (hc : η < cost b n L) : cell b n L ≤ cost b n L + η := by
  obtain ⟨z,hz⟩ := phase_cell b n L
  have hu := (cell_bounds b n L).2
  have ha := abs_le.mp hd
  have hs : z ≤ round (phase b n) := by
    by_contra! h
    have h' : (round (phase b n) : ℝ) + 1 ≤ z := by
      exact_mod_cast (show round (phase b n) + 1 ≤ z by omega)
    linarith
  have hs' : (z:ℝ) ≤ round (phase b n) := by exact_mod_cast hs
  linarith

theorem raw_switch_lower (b N L : ℕ) :
    (switches b N:ℝ) / 4 - budget b N L ≤ residueSum b N L / 2^L := by
  rw [switches_sum, ← sum_cost, residueSum, sum_div, sum_div, ← sum_sub_distrib]
  refine sum_le_sum fun n _ ↦ ?_
  change _ ≤ cell b n L
  by_cases h : switch b n
  · have hi := switch_dist h
    have hh : circleDist (cell b n L) ≤ cell b n L := by
      simpa [circleDist, abs_of_pos (cell_bounds b n L).1] using round_le (cell b n L) 0
    rw [show flag (switch b n) = 1 by simp [flag, h]]
    unfold distAt at hi
    linarith [abs_le.mp (orbit_error b n L)]
  rw [show flag (switch b n) = 0 by simp [flag, h]]
  linarith [cost_nonneg b n L, (cell_bounds b n L).1]

end RokickiConstant.GapCarry
