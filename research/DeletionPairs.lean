/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.DeletionLacunary
import RokickiConstant.General.Decoding

/-! # A deterministic sequence of disjoint 10 pairs in the actual prime digits -/

open Filter Topology Finset Real
namespace RokickiConstant.SparseDeletion

/-- A chosen pair for the output position m and the zero-based pair number k. -/
def isPair (k m : ℕ) : Prop :=
  rokickiDigit (m + k) = 1 ∧ rokickiDigit (m + k + 1) = 0

theorem exists_pair (k N : ℕ) : ∃ m ≥ N, isPair k m := by
  obtain ⟨u, hu, hd⟩ := rokickiDigit_frequently_ne_zero (N + k)
  obtain ⟨v, hv, he⟩ := rokickiDigit_frequently_ne_one u
  by_contra! h
  have hj (j : ℕ) : u ≤ j → rokickiDigit j = 1 := by
    intro hle
    induction j, hle using Nat.le_induction with
    | base => exact (Nat.le_one_iff_eq_zero_or_eq_one.mp (rokickiDigit_le_one _)).resolve_left hd
    | succ j hj ih =>
      have hh := h (j - k) (by omega)
      rw [isPair, Nat.sub_add_cancel (by omega : k ≤ j)] at hh
      exact (Nat.le_one_iff_eq_zero_or_eq_one.mp (rokickiDigit_le_one _)).resolve_left
        (fun hzero ↦ hh ⟨ih, hzero⟩)
  exact he (hj v hv)

open Classical in
/-- After removing one digit per earlier pair, the first available output
position at or beyond the prescribed cutoff. -/
noncomputable def nextPair (k N : ℕ) : ℕ := Nat.find (exists_pair k N)

theorem nextPair_spec (k N : ℕ) : N ≤ nextPair k N ∧ isPair k (nextPair k N) := by
  classical
  exact Nat.find_spec (exists_pair k N)

/-- A rapidly increasing concrete sequence. Input pairs start at pairSlot k + k. -/
noncomputable def pairSlot : ℕ → ℕ
  | 0 => nextPair 0 0
  | k + 1 => nextPair (k + 1) ((k + 2) * (pairSlot k + 1) + k)

theorem pairSlot_pair (k : ℕ) : isPair k (pairSlot k) := by
  cases k <;> rw [pairSlot] <;> exact (nextPair_spec _ _).2

theorem pairSlot_step (k : ℕ) :
    (k + 2) * (pairSlot k + 1) + k ≤ pairSlot (k + 1) := by
  rw [pairSlot]
  exact (nextPair_spec _ _).1

theorem pairSlot_rapid : rapid pairSlot := by
  refine ⟨strictMono_nat_of_lt_succ fun k ↦ ?_, fun D ↦ ?_⟩
  · nlinarith [pairSlot_step k]
  · filter_upwards [eventually_ge_atTop D] with k hk
    exact (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega : D ≤ k + 2)) _).trans
      (pairSlot_step k)

theorem pairSlot_sq (k : ℕ) : k ^ 2 ≤ pairSlot k := by
  cases k with
  | zero => simp
  | succ k =>
    refine le_trans ?_ (pairSlot_step k)
    have h : k ≤ pairSlot k := pairSlot_rapid.1.id_le k
    nlinarith [Nat.mul_le_mul_left k h]

open Classical in
/-- Number of chosen pairs strictly before the output index n. -/
noncomputable def earlier (n : ℕ) := Nat.count (· ∈ Set.range pairSlot) n

theorem earlier_pair (k : ℕ) : earlier (pairSlot k) = k := by
  classical
  have he : {n ∈ range (pairSlot k) | n ∈ Set.range pairSlot} = (range k).image pairSlot := by
    ext n
    simp only [mem_filter, mem_range, Set.mem_range, mem_image]
    constructor
    · rintro ⟨h, j, rfl⟩
      exact ⟨j, pairSlot_rapid.1.lt_iff_lt.mp h, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨pairSlot_rapid.1 hj, j, rfl⟩
  rw [earlier, Nat.count_eq_card_filter_range, he,
    card_image_of_injective _ pairSlot_rapid.1.injective, card_range]

theorem earlier_le (m : ℕ) : earlier m ≤ m.sqrt + 1 := by
  classical
  rw [← earlier_pair (m.sqrt + 1)]
  exact Nat.count_monotone _ ((Nat.lt_succ_sqrt' m).le.trans (pairSlot_sq _))

end RokickiConstant.SparseDeletion
