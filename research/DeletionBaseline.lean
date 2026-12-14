/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.DeletionAlgebraicTargets

/-! # Finite baseline deletions have distinct affine readings -/

open Filter Topology Real Finset
namespace RokickiConstant.SparseDeletion

/-- After pair k, leave the remaining prime word intact. -/
noncomputable def finiteDigits (k m : ℕ) :=
  if m ≤ pairSlot k then rokickiDigit (baseline m) else rokickiDigit (m + (k + 1))

noncomputable def finiteValue (k : ℕ) := binaryTail (finiteDigits k) 0

theorem finite_bit (k m : ℕ) : finiteDigits k m ≤ 1 := by
  unfold finiteDigits
  split <;> exact rokickiDigit_le_one _

theorem finite_agree (k m : ℕ) (hm : m < pairSlot (k + 1)) :
    finiteDigits k m = rokickiDigit (baseline m) := by
  classical
  rw [finiteDigits]
  split
  · rfl
  rename_i h
  have hn : m ∉ Set.range pairSlot := by
    rintro ⟨j, rfl⟩
    have := pairSlot_rapid.1.lt_iff_lt.mp hm
    exact h (pairSlot_rapid.1.monotone (by omega))
  have hc : earlier m = k + 1 := by
    have hl : earlier (pairSlot k + 1) ≤ earlier m := Nat.count_monotone _ (by omega)
    have hu : earlier m ≤ earlier (pairSlot (k + 1)) := Nat.count_monotone _ hm.le
    have he : earlier (pairSlot k + 1) = earlier (pairSlot k) + 1 := by
      simp [earlier, Nat.count_succ]
    rw [he, earlier_pair] at hl
    rw [earlier_pair] at hu
    exact le_antisymm hu hl
  rw [baseline, outside_choice _ hn, start, hc]

theorem finite_grid (k : ℕ) :
    ∃ z : ℤ, (2 : ℝ) ^ (pairSlot k + 1) *
      (finiteValue k - 2 ^ (k + 1) * rokickiConstant) = z := by
  let m := pairSlot k + 1
  have he : binaryTail (finiteDigits k) m = binaryTail rokickiDigit (m + (k + 1)) := by
    unfold binaryTail
    refine tsum_congr fun i ↦ ?_
    rw [finiteDigits]
    split
    · unfold m at *; omega
    rw [add_right_comm m]
  refine ⟨((∑ i ∈ range m, finiteDigits k (0 + i) * 2 ^ (m - 1 - i) : ℕ) : ℤ) -
    ((∑ i ∈ range (m + (k + 1)), rokickiDigit (0 + i) * 2 ^ (m + (k + 1) - 1 - i) : ℕ) : ℤ), ?_⟩
  rw [mul_sub, ← mul_assoc, ← pow_add, finiteValue, rokickiConstant, ← binaryTail_zero,
    two_pow_mul_binaryTail (finite_bit k), two_pow_mul_binaryTail rokickiDigit_le_one,
    zero_add, zero_add, he, add_sub_add_right_eq_sub, Int.cast_sub, Int.cast_natCast,
    Int.cast_natCast]

theorem finite_ne (k : ℕ) : finiteValue (k + 1) ≠ finiteValue k := by
  intro he
  obtain ⟨u, hu⟩ := finite_grid k
  obtain ⟨v, hv⟩ := finite_grid (k + 1)
  have hx := (eq_div_iff (by positivity : (2 : ℝ) ^ (pairSlot k + 1) ≠ 0)).mpr
    ((mul_comm _ _).trans hu)
  have hy := (eq_div_iff (by positivity : (2 : ℝ) ^ (pairSlot (k + 1) + 1) ≠ 0)).mpr
    ((mul_comm _ _).trans hv)
  apply irrational_rokickiConstant'.ne_rat
    (((u : ℚ) / 2 ^ (pairSlot k + 1) - v / 2 ^ (pairSlot (k + 1) + 1)) / 2 ^ (k + 1))
  push_cast
  rw [← hx, ← hy, he, pow_succ _ (k+1)]
  field_simp
  ring

end RokickiConstant.SparseDeletion
