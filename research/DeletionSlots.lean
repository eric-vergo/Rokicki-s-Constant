/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.DeletionPrefix

/-! # Verifying the first seven pair slots by extraction from the prime input -/

open Real
namespace RokickiConstant.SparseDeletion

theorem pair_iff_input {k m : ℕ} (h : m+k+2 ≤ 12288) :
    isPair k m ↔ inputWord (m+k+2) % 4 = 2 := by
  rw [isPair, ← inputWord_eq h, word_succ, word_succ]
  have := rokickiDigit_le_one (m+k)
  have := rokickiDigit_le_one (m+k+1)
  omega

def matchSlot (k n m : ℕ) : Prop :=
  n ≤ m ∧ m+k+2 ≤ 12288 ∧ inputWord (m+k+2) % 4 = 2 ∧
    ∀ j : Fin (m-n), inputWord (n+j.val+k+2) % 4 ≠ 2

instance (k n m : ℕ) : Decidable (matchSlot k n m) := by unfold matchSlot; infer_instance

theorem nextPair_eq_of_match {k n m : ℕ} (h : matchSlot k n m) :
    nextPair k n = m := by
  classical
  obtain ⟨hn, hb, hm, he⟩ := h
  have hl : nextPair k n ≤ m := Nat.find_min' (exists_pair k n)
    ⟨hn, (pair_iff_input hb).mpr hm⟩
  obtain ⟨h₁, h₂⟩ := nextPair_spec k n
  by_contra hne
  have hh := he ⟨nextPair k n - n, by omega⟩
  rw [Nat.add_sub_of_le h₁] at hh
  exact hh ((pair_iff_input (by omega)).mp h₂)

theorem pairSlot_zero : pairSlot 0 = 0 := by
  rw [pairSlot]
  exact nextPair_eq_of_match (by decide +kernel)

theorem pairSlot_one : pairSlot 1 = 2 := by
  rw [pairSlot, pairSlot_zero]
  exact nextPair_eq_of_match (by decide +kernel)

theorem pairSlot_two : pairSlot 2 = 11 := by
  rw [pairSlot, pairSlot_one]
  exact nextPair_eq_of_match (by decide +kernel)

theorem pairSlot_three : pairSlot 3 = 51 := by
  rw [pairSlot, pairSlot_two]
  exact nextPair_eq_of_match (by decide +kernel)

theorem pairSlot_four : pairSlot 4 = 263 := by
  rw [pairSlot, pairSlot_three]
  exact nextPair_eq_of_match (by decide +kernel)

theorem pairSlot_five : pairSlot 5 = 1589 := by
  rw [pairSlot, pairSlot_four]
  exact nextPair_eq_of_match (by decide +kernel)

theorem pairSlot_six : pairSlot 6 = 11138 := by
  rw [pairSlot, pairSlot_five]
  exact nextPair_eq_of_match (by decide +kernel)

end RokickiConstant.SparseDeletion
