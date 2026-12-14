/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.GapTailScale

/-! # A finite gap statistic at sublinear packet depth suffices -/

open Filter Real Topology
namespace RokickiConstant.GapCarry
open ErdosTailOrbit

theorem shellTailLaw_proof : shellTailLaw := by
  intro L hL
  have ht (c : ℕ) (hc : 0 < c) :
      Tendsto (fun n : ℕ ↦ primeTail (c*n+L n) / (n * log n)) atTop (𝓝 (c : ℝ)) := by
    refine scale_transport primeTail_scale
      (tendsto_atTop_mono (f := id) (fun n ↦ ?_) tendsto_id) (by positivity) ?_
    · exact (Nat.le_mul_of_pos_left n hc).trans (Nat.le_add_right _ _)
    · have h := hL.const_add (c : ℝ)
      rw [add_zero] at h
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      rw [Nat.cast_add, Nat.cast_mul, add_div, mul_div_cancel_right₀ _ (by positivity)]
  simpa only [one_mul, ← sub_div, Nat.cast_ofNat, Nat.cast_one, show (2:ℝ)-1=1 by norm_num]
    using (ht 2 (by decide)).sub (ht 1 (by decide))

theorem meanCarryCriterion_proof : meanCarryCriterion := by
  intro h
  rintro ⟨q, hq⟩
  obtain ⟨L, δ, hd, hL, hh⟩ := h q.den q.pos
  obtain ⟨N, hw, hu, hn⟩ := (hh.and_eventually (((shellTailLaw_proof L hL).eventually
    (gt_mem_nhds (show (1 : ℝ) < 1+δ by linarith))).and (eventually_gt_atTop 1))).exists
  have hn' : 1 < (N : ℝ) := by exact_mod_cast hn
  have hp := log_pos hn'
  have hl := (div_lt_iff₀ (by positivity)).mp hu
  have hd' : 0 < (q.den : ℝ) := by exact_mod_cast q.pos
  linarith [meanCarryLaw_proof q hq N (L N), mul_lt_mul_of_pos_left hl hd']

end RokickiConstant.GapCarry
