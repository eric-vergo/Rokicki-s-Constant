/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapLogSwitch
import research.GapSmallTail

/-! # Uniform switch bounds for the positive packet mean -/

open Finset Filter Real
namespace RokickiConstant.GapCarry
open ErdosTailOrbit

private theorem raw_local {b : ℕ} (hb : 0 < b) (n L j : ℕ) :
    cell b n L ≤ cost b n L + flag (1 / 2^j < distAt b n) + 1 / 2^j +
      flag (gapTail (n+L) ≤ 2^L / (2^j * b : ℝ)) := by
  have hc := cost_nonneg b n L
  have hu : cell b n L ≤ 1 := (div_le_one (by positivity)).mpr (residue_bounds b n L).2
  have hf := (flag_bounds (1 / 2^j < distAt b n)).1
  have hg := (flag_bounds (gapTail (n+L) ≤ 2^L / (2^j * b : ℝ))).1
  have hp : 0 < 1 / (2:ℝ)^j := by positivity
  by_cases h : 1 / 2^j < distAt b n
  · rw [show flag (1 / 2^j < distAt b n) = 1 by simp only [flag, h, ite_true]]
    linarith
  by_cases ht : gapTail (n+L) ≤ 2^L / (2^j * b : ℝ)
  · rw [show flag (gapTail (n+L) ≤ 2^L / (2^j * b : ℝ)) = 1 by simp [flag,ht]]
    linarith
  have hm : 1 / 2^j < cost b n L := by
    rw [cost, div_lt_div_iff₀ (by positivity) (by positivity)]
    rw [not_le, div_lt_iff₀ (by positivity)] at ht
    linarith
  linarith only [cell_le_of_near (not_lt.mp h) hm, hf, hg]

theorem logScaleLaw_proof : logScaleLaw := by
  classical
  obtain ⟨C,hC,h⟩ := smallTailLaw_proof
  refine ⟨C,hC,h.mono ?_⟩
  intro N hN b L j hb hL
  refine ⟨raw_switch_lower b N L, ?_⟩
  have hs := sum_le_sum (s := Ico N (2*N)) fun i _ ↦ raw_local hb i L j
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_cost, sum_const, Nat.card_Ico,
    show 2*N-N=N by omega, nsmul_eq_mul, ← mul_div_assoc, mul_one] at hs
  rw [residueSum, sum_div]
  refine hs.trans (add_le_add (add_le_add (add_le_add le_rfl (large_dist_count b N j))
    le_rfl) ?_)
  have ht := hN L hL (2^L / (2^j * b : ℝ)) (by positivity)
  rw [div_div] at ht
  simpa only [flag, sum_boole] using ht

end RokickiConstant.GapCarry
