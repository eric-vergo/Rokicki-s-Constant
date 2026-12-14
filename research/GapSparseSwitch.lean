/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.GapSwitch

/-! # An integer test that detects sparse binary changes up to an explicit cost -/

open Finset
namespace RokickiConstant.GapCarry

open Classical in
noncomputable def flag (P : Prop) : ℝ := if P then 1 else 0

theorem flag_bounds (P : Prop) : 0 ≤ flag P ∧ flag P ≤ 1 := by
  unfold flag
  split <;> norm_num

theorem switches_sum (b N : ℕ) :
    (switches b N : ℝ) = ∑ n ∈ Ico N (2*N), flag (switch b n) := by
  classical
  simp [switches, flag]

theorem hits_sum (q b N L : ℕ) :
    (hits q b N L : ℝ) = ∑ n ∈ Ico N (2*N), flag (hit q b n L) := by
  classical
  rw [hits, natCast_card_filter]
  refine sum_congr rfl fun n _ ↦ ?_
  by_cases h : hit q b n L <;> unfold hit at h <;> simp [flag, hit, h]

theorem switch_shift (b N j : ℕ) :
    ∑ n ∈ Ico N (2*N), flag (switch b (n+j)) ≤ (switches b N : ℝ) + j := by
  let f := fun n ↦ flag (switch b n)
  have hl (k : ℕ) : ∑ i ∈ range (k+j), f i =
      ∑ i ∈ range j, f i + ∑ i ∈ range k, f (i+j) := by
    rw [add_comm k, sum_range_add]
    simp_rw [add_comm j]
  have ht : ∑ i ∈ range (2*N+j), f i ≤ ∑ i ∈ range (2*N), f i + j := by
    rw [sum_range_add]
    exact add_le_add_right ((sum_le_sum (fun i _ ↦ (flag_bounds (switch b (2*N+i))).2)).trans_eq
      (by simp)) _
  have hb : ∑ i ∈ range N, f i ≤ ∑ i ∈ range (N+j), f i :=
    sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_add_right N j)) (fun _ _ _ ↦
      (flag_bounds _).1)
  rw [hl] at ht hb
  rw [switches_sum, sum_Ico_eq_sub _ (by omega), sum_Ico_eq_sub _ (by omega)]
  unfold f at ht hb
  linarith

theorem dist_doubles {b n : ℕ} (h : ¬switch b n) :
    distAt b (n+1) = 2*distAt b n := by
  rw [distAt_step, min_eq_left (by linarith [nonswitch_dist h])]

theorem sparse_lower (b n L : ℕ) :
    flag (switch b n) ≤ flag (hit 8 b n L) + 8*cost b n L := by
  have hp := cost_nonneg b n L
  by_cases h : switch b n
  · by_cases hu : hit 8 b n L
    · simp [flag, h, hu, hp]
    have hm := switch_dist h
    unfold distAt at hm
    have hl := lt_of_not_ge (mt (hit_iff 8 b n L (by decide)).mpr hu)
    norm_num at hl
    linarith [abs_le.mp (orbit_error b n L), (flag_bounds (switch b n)).2,
      (flag_bounds (hit 8 b n L)).1]
  · simpa [flag, h] using add_nonneg (flag_bounds (hit 8 b n L)).1
      (mul_nonneg (show (0 : ℝ) ≤ 8 by norm_num) hp)

theorem sparse_upper (b n L : ℕ) :
    flag (hit 8 b n L) ≤ flag (switch b n) + flag (switch b (n+1)) +
      flag (switch b (n+2)) + 16*cost b n L := by
  have hp := cost_nonneg b n L
  have hb := (flag_bounds (hit 8 b n L)).2
  have h₀ := (flag_bounds (switch b n)).1
  have h₁ := (flag_bounds (switch b (n+1))).1
  have h₂ := (flag_bounds (switch b (n+2))).1
  by_cases h : hit 8 b n L
  · by_cases h0 : switch b n
    · linarith [show flag (switch b n) = 1 by simp [flag, h0]]
    by_cases h1 : switch b (n+1)
    · linarith [show flag (switch b (n+1)) = 1 by simp [flag, h1]]
    by_cases h2 : switch b (n+2)
    · linarith [show flag (switch b (n+2)) = 1 by simp [flag, h2]]
    have ht := nonswitch_dist h2
    rw [dist_doubles h1, dist_doubles h0] at ht
    have hu := (hit_iff 8 b n L (by decide)).mp h
    norm_num at hu
    unfold distAt at ht
    linarith [abs_le.mp (orbit_error b n L)]
  · linarith [show flag (hit 8 b n L) = 0 by simp [flag, h]]

theorem sparseSwitchLaw_proof : sparseSwitchLaw := by
  intro b N L
  constructor
  · rw [switches_sum, hits_sum, ← sum_cost, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun n _ ↦ sparse_lower b n L
  · have h := sum_le_sum (s := Ico N (2*N)) fun n _ ↦ sparse_upper b n L
    simp only [sum_add_distrib, ← mul_sum, ← hits_sum, ← switches_sum, sum_cost] at h
    have h₁ := switch_shift b N 1
    have h₂ := switch_shift b N 2
    push_cast at h₁ h₂
    linarith

end RokickiConstant.GapCarry
