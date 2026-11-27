/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseRunBoundaryTargets
import research.IncreasingRunWords

/-! # Two absolute-index run starts in the increasing-run model -/

namespace RokickiConstant.IncreasingRun

/-- The run of ones beginning at j² (j > 0) starts immediately after a zero. -/
private theorem digit_before_square (j : ℕ) : digit ((j + 1) * (j + 1) - 1) = 0 := by
  rw [show (j + 1) * (j + 1) - 1 = j * (j + 1) + j by
    simp [Nat.add_mul]]
  exact digit_zero_run le_rfl

/-- Runs of ones start in each square residue s² modulo k, including classes zero and one. -/
theorem recurrentRunStart_square (k s : ℕ) (hk : 0 < k) :
    CrossBase.recurrentRunStart (fun n ↦ (digit n).val) k (s * s % k) := by
  intro L N
  let j := k * (max L N + 1) + s
  have hmul : max L N + 1 ≤ k * (max L N + 1) := Nat.le_mul_of_pos_left _ hk
  have hj : 0 < j := by dsimp [j]; omega
  have hL : L ≤ j := by dsimp [j]; omega
  have hN : N < j := by dsimp [j]; omega
  refine ⟨j * j, hN.trans_le (Nat.le_mul_of_pos_left _ hj), ?_, ?_, ?_⟩
  · simp [j, Nat.mul_mod]
  · obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    have h₁ := digit_before_square a
    have h₂ := digit_one_run (i := 0) (j := a + 1) (by omega)
    simp only [Nat.add_zero] at h₂
    change (digit (j * j - 1)).val ≠ (digit (j * j)).val
    rw [ha]
    change (digit ((a + 1) * (a + 1) - 1)).val ≠ (digit ((a + 1) * (a + 1))).val
    rw [h₁, h₂]
    decide
  · intro i hi
    have h₁ := digit_one_run (i := 0) (j := j) hj
    simp only [Nat.add_zero] at h₁
    change (digit (j * j + i)).val = (digit (j * j)).val
    rw [h₁, digit_one_run (hi.trans_le hL)]

/-- Every k ≥ 2 has distinct genuine run-start phases zero and one. -/
theorem recurrentRunStart_zero_one {k : ℕ} (hk : 2 ≤ k) :
    CrossBase.recurrentRunStart (fun n ↦ (digit n).val) k 0 ∧
    CrossBase.recurrentRunStart (fun n ↦ (digit n).val) k 1 := by
  constructor
  · simpa using recurrentRunStart_square k 0 (by omega)
  · simpa [Nat.mod_eq_of_lt (by omega : 1 < k)] using recurrentRunStart_square k 1 (by omega)

end RokickiConstant.IncreasingRun
#print axioms RokickiConstant.IncreasingRun.recurrentRunStart_zero_one
