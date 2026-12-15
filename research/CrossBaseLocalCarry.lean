/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseLocalTargets

/-! # An exact recurrence and its three-bit integer part -/

namespace RokickiConstant.CrossBase.Sync

variable {d : ℕ → ℕ} {s : ℤ}

/-- The real error after removing the three-bit integer carry. -/
noncomputable def residual (d : ℕ → ℕ) (s : ℤ) (i : ℕ) : ℝ :=
  3 * binaryTail d (2 * i) - s * expansionTail 4 d i - state d i

/-- This recurrence applies to every binary word, independent of rationality. -/
theorem residual_step (hd : ∀ i, d i ≤ 1) (hs : s = 1 ∨ s = -1) (i : ℕ) :
    residual d s (i + 1) = 4 * residual d s i + s * (correction d s i : ℝ) := by
  have h := two_pow_mul_binaryTail hd (2 * i) 2
  norm_num [Finset.sum_range_succ] at h
  unfold residual correction defect
  rw [show 2 * (i + 1) = 2 * i + 2 by omega, expansionTail_succ (by decide)
    (fun j ↦ (hd j).trans_lt (by decide : 1 < 4))]
  rcases hs with rfl | rfl <;> push_cast <;> linarith

theorem residual_bound (hd : ∀ i, d i ≤ 1) (hs : s = 1 ∨ s = -1) (i : ℕ) :
    |residual d s i| ≤ 4 := by
  have hx := binaryTail_mem_Icc hd (2 * i)
  have hy := expansionTail_binary_mem_Icc (by decide : 2 ≤ 4) hd i
  norm_num at hy
  have hc : 0 ≤ state d i ∧ state d i ≤ 3 := by
    have := hd (2 * i)
    unfold state tag
    split <;> omega
  have hc' : 0 ≤ (state d i : ℝ) ∧ (state d i : ℝ) ≤ 3 := by exact_mod_cast hc
  rw [abs_le, residual]
  rcases hs with rfl | rfl <;> push_cast <;> constructor <;>
    linarith [hx.1, hx.2, hy.1, hy.2, hc'.1, hc'.2]

/-- Every integer within one third of three times the binary reading
is uniquely determined by the first three bits. -/
theorem state_eq (hd : ∀ i, d i ≤ 1) {z : ℤ} (i : ℕ)
    (hz : |3 * binaryTail d (2 * i) - z| ≤ 1 / 3) : state d i = z := by
  have h := two_pow_mul_binaryTail hd (2 * i) 3
  norm_num [Finset.sum_range_succ] at h
  have hi := binaryTail_mem_Icc hd (2 * i + 3)
  rw [abs_le] at hz
  let u : ℤ := 4 * (d (2 * i) : ℤ) + 2 * d (2 * i + 1) + d (2 * i + 2)
  have hh : 9 * (u : ℝ) ≤ 24 * z + 8 ∧ 24 * (z : ℝ) ≤ 9 * (u + 1) + 8 := by
    dsimp [u]
    push_cast
    constructor <;> linarith [hi.1, hi.2, hz.1, hz.2]
  have hh' : 9 * u ≤ 24 * z + 8 ∧ 24 * z ≤ 9 * (u + 1) + 8 := by exact_mod_cast hh
  have h₀ := hd (2 * i)
  have h₁ := hd (2 * i + 1)
  have h₂ := hd (2 * i + 2)
  dsimp [u] at hh'
  unfold state tag
  split_ifs <;> interval_cases d (2 * i) <;> omega

end RokickiConstant.CrossBase.Sync

#print axioms RokickiConstant.CrossBase.Sync.residual_step
#print axioms RokickiConstant.CrossBase.Sync.state_eq
