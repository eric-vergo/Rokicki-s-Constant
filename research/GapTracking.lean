/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.GapBand

/-! # Tracking switches by a finite test at the same threshold -/

open Finset
namespace RokickiConstant.GapCarry

theorem local_band (b n L k : ℕ) :
    |flag (switch b n) - flag (hit 4 b n L)| ≤
      flag (band b k n) + 2^(k+3)*cost b n L := by
  have h₀ := (flag_bounds (band b k n)).1
  have h₁ := mul_nonneg (show (0 : ℝ) ≤ 2^(k+3) by positivity) (cost_nonneg b n L)
  have hu : |flag (switch b n) - flag (hit 4 b n L)| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [flag_bounds (switch b n), flag_bounds (hit 4 b n L)]
  by_cases he : 1 ≤ 2^(k+3)*cost b n L
  · linarith
  by_cases hb : band b k n
  · linarith [show flag (band b k n) = 1 by simp [flag, hb]]
  have hc : cost b n L < 1/2^(k+3) :=
    (lt_div_iff₀ (by positivity)).mpr (by rwa [mul_comm, ← not_le])
  have hd := abs_le.mp (orbit_error b n L)
  have hf := hit_iff 4 b n L (by decide)
  norm_num at hf
  have hi : switch b n ↔ hit 4 b n L := by
    rw [hf]
    constructor
    · intro hs
      by_contra! hm
      have ht := switch_dist hs
      unfold distAt at ht
      apply hb
      unfold band distAt
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · intro hm
      by_contra hs
      have ht := nonswitch_dist hs
      unfold distAt at ht
      apply hb
      unfold band distAt
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [hi, sub_self, abs_zero]
  exact add_nonneg h₀ h₁

theorem switchTrackingLaw_proof : switchTrackingLaw := by
  classical
  intro b N L k hk
  have hh : ∑ n ∈ Ico N (2*N), flag (band b k n) ≤ 1 + (N : ℝ)/k := by
    let S := (Ico N (2*N)).filter (band b k)
    have hs := spaced_count (S := S) hk (filter_subset _ _) (fun _ hn _ hm ↦
      band_separated hk (mem_filter.mp hn).2 (mem_filter.mp hm).2)
    simpa [S, flag] using hs
  rw [switches_sum, hits_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun n _ ↦ local_band b n L k).trans ?_)
  rw [sum_add_distrib, ← mul_sum, sum_cost]
  exact add_le_add_left hh _

end RokickiConstant.GapCarry
