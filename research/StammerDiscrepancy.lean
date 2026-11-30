/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.StammerDiscrepancyTargets

/-! # Endpoint control of the imbalance of complete repeated words -/

open Finset

namespace RokickiConstant.Stammer

theorem one_le_abs_excess {u p : ℕ} (h : excess u p ≠ 0) : 1 ≤ |excess u p| := by
  let z : ℤ := 2 * (∑ i ∈ range p, (Real.rokickiDigit (u+i) : ℤ)) - p
  have hz : excess u p = (z : ℝ) := by simp [excess, z]
  have hz₀ : z ≠ 0 := fun he ↦ h (by rw [hz, he]; norm_num)
  rw [hz, ← Int.cast_abs]
  exact_mod_cast Int.one_le_abs hz₀

theorem excess_add (u p q : ℕ) : excess u (p + q) = excess u p + excess (u + p) q := by
  simp [excess, sum_range_add, Nat.add_assoc]
  ring

theorem excess_copies {u p r : ℕ}
    (h : ∀ j < r, ∀ i < p, Real.rokickiDigit (u + j * p + i) = Real.rokickiDigit (u + i)) :
    excess u (r * p) = r * excess u p := by
  induction r with
  | zero => simp [excess]
  | succ r ih =>
    have he : excess (u + r * p) p = excess u p := by
      unfold excess
      congr 2
      apply Finset.sum_congr rfl
      intro i hi
      rw [h r (Nat.lt_succ_self _) i (mem_range.mp hi)]
    rw [Nat.succ_mul, excess_add, ih (fun j hj ↦ h j (Nat.lt_succ_of_lt hj)), he]
    push_cast
    ring

theorem repeatedExcessLaw_of_prefix {C c : ℝ} (hC : 0 < C) (hc : 0 < c)
    (h : ∀ n, |excess 0 n| ≤ C * scale c n) : repeatedExcessLaw := by
  refine ⟨C, c, hC, hc, fun u p r hr ↦ ?_⟩
  have he := excess_add 0 u (r * p)
  rw [zero_add, excess_copies hr] at he
  calc
    (r : ℝ) * |excess u p| = |excess 0 (u + r * p) - excess 0 u| := by
      simp [he, abs_mul]
    _ ≤ |excess 0 (u + r * p)| + |excess 0 u| := abs_sub _ _
    _ ≤ _ := by linarith [h (u + r * p), h u]

end RokickiConstant.Stammer
