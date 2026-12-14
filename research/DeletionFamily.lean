/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.DeletionSelector
import research.DeletionLiouville
import Mathlib.Data.Nat.Pairing

/-! # A countable family of deterministic sparse deletions of the prime word -/

open Filter Topology Real
namespace RokickiConstant.SparseDeletion

/-- The baseline always retains the zero in a chosen pair. -/
noncomputable def baseline := selector (fun _ ↦ False)

/-- The i-th output keeps a one at precisely those chosen pairs carrying label i. -/
noncomputable def member (i : ℕ) := selector (fun k ↦ k.unpair.1 = i)

open Classical in
/-- The difference word is supported on exactly one class of chosen pairs. -/
noncomputable def marked (i m : ℕ) : ℕ :=
  if m ∈ Set.range pairSlot ∧ (earlier m).unpair.1 = i then 1 else 0

theorem marked_bit (i m : ℕ) : marked i m ≤ 1 := by
  unfold marked
  split <;> decide

theorem marked_pair (i k : ℕ) :
    marked i (pairSlot k) = if k.unpair.1 = i then 1 else 0 := by
  simp [marked, earlier_pair]

theorem member_digit (i m : ℕ) :
    rokickiDigit (member i m) = rokickiDigit (baseline m) + marked i m := by
  classical
  by_cases h : m ∈ Set.range pairSlot
  · obtain ⟨k, rfl⟩ := h
    obtain ⟨hl, hr⟩ := pairSlot_pair k
    rw [baseline, (pair_choice _ k).2 (by simp), hr, marked_pair, zero_add, member]
    split
    · rename_i h
      rw [(pair_choice _ k).1 h, hl]
    · rename_i h
      rw [(pair_choice _ k).2 h, hr]
  · rw [member, baseline, outside_choice _ h, outside_choice _ h]
    simp [marked, h]

theorem member_difference (i : ℕ) :
    primeReading (member i) - primeReading baseline = binaryTail (marked i) 0 := by
  have hs (s : ℕ → ℕ) := summable_binaryTail (d := rokickiDigit ∘ s)
    (fun j ↦ rokickiDigit_le_one _) 0
  rw [primeReading, primeReading, binaryTail, binaryTail, binaryTail,
    ← (hs (member i)).tsum_sub (hs baseline)]
  refine tsum_congr fun k ↦ ?_
  simp [member_digit, add_div]

theorem primeDeletionLaw_proof : primeDeletionLaw := by
  refine ⟨baseline, member, selector_sparse _, fun i ↦ selector_sparse _, ?_⟩
  have hs (i m : ℕ) (hm : m ∉ Set.range pairSlot) : marked i m = 0 := by simp [marked, hm]
  have hm (i : ℕ) : ∃ᶠ k in atTop,
      marked i (pairSlot k) = 1 ∧ ∀ j, j ≠ i → marked j (pairSlot k) = 0 := by
    rw [frequently_atTop]
    intro n
    refine ⟨i.pair n, Nat.right_le_pair i n, by simp [marked_pair], ?_⟩
    intro j hj
    simp [marked_pair, Ne.symm hj]
  have hl := supported_grid pairSlot_rapid marked_bit hs hm
  have he (i j) : primeReading (member i) - primeReading (member j) =
      binaryTail (marked i) 0 - binaryTail (marked j) 0 := by
    rw [← member_difference, ← member_difference]
    ring
  simp_rw [member_difference, he]
  exact hl

end RokickiConstant.SparseDeletion
