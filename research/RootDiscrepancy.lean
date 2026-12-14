/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.RootDiscrepancyTargets
import research.StammerDiscrepancy

/-! # The inverse square-root period bound from the two endpoints -/

open Filter Real

namespace RokickiConstant.Stammer

/-- A uniform prefix discrepancy bound yields a period bound proportional to the
absolute excess, with the same threshold for all positive occupied fractions. -/
theorem rootPeriodBound_of_prefix (h : rootPrefixBound) : rootPeriodBound := by
  obtain ⟨C, hC, hb⟩ := h
  refine ⟨2*C, by positivity, ?_⟩
  filter_upwards [hb, eventually_ge_atTop 1] with N hN hpos
  intro U P R δ hend hδ hcopies
  have hU : U ≤ N := by omega
  have he := excess_add 0 U (R * P)
  rw [zero_add, excess_copies hcopies] at he
  have hbound : (R : ℝ) * |excess U P| ≤ 2*C * rootIndexError N := calc
    _ = |excess 0 (U + R*P) - excess 0 U| := by simp [he, abs_mul]
    _ ≤ _ := abs_sub _ _
    _ ≤ _ := by linarith [hN U hU, hN _ hend]
  have hp : 0 < sqrt (N : ℝ) := sqrt_pos.2 (by exact_mod_cast (by omega : 0 < N))
  apply (mul_le_mul_iff_of_pos_right hp).mp
  calc
    _ = (δ * N) * |excess U P| := by rw [mul_assoc, mul_assoc, ← sq, sq_sqrt (by positivity)]; ring
    _ ≤ ((R : ℝ) * P) * |excess U P| := by gcongr
    _ = (R * |excess U P|) * P := by ring
    _ ≤ (2*C * rootIndexError N) * P := by gcongr
    _ = _ := by unfold rootIndexError; ring

end RokickiConstant.Stammer
