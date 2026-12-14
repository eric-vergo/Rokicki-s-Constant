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
/-- The difference word is supported on switched pairs. -/
noncomputable def switched (a : ℕ → Prop) (m : ℕ) : ℕ :=
  if m ∈ Set.range pairSlot ∧ a (earlier m) then 1 else 0

theorem switched_bit (a : ℕ → Prop) (m : ℕ) : switched a m ≤ 1 := by
  unfold switched
  split <;> decide

open Classical in
theorem switched_pair (a : ℕ → Prop) (k : ℕ) :
    switched a (pairSlot k) = if a k then 1 else 0 := by
  simp [switched, earlier_pair]

theorem selector_digit (a : ℕ → Prop) (m : ℕ) :
    rokickiDigit (selector a m) = rokickiDigit (baseline m) + switched a m := by
  classical
  by_cases h : m ∈ Set.range pairSlot
  · obtain ⟨k, rfl⟩ := h
    obtain ⟨hl, hr⟩ := pairSlot_pair k
    rw [baseline, (pair_choice (fun _ ↦ False) k).2 (by simp), hr, switched_pair, zero_add]
    split
    · rename_i h
      rw [(pair_choice _ k).1 h, hl]
    · rename_i h
      rw [(pair_choice _ k).2 h, hr]
  · rw [baseline, outside_choice _ h, outside_choice _ h]
    simp [switched, h]

theorem selector_difference (a : ℕ → Prop) :
    primeReading (selector a) - primeReading baseline = binaryTail (switched a) 0 := by
  have hs (s : ℕ → ℕ) := summable_binaryTail (d := rokickiDigit ∘ s)
    (fun j ↦ rokickiDigit_le_one _) 0
  rw [primeReading, primeReading, binaryTail, binaryTail, binaryTail,
    ← (hs (selector a)).tsum_sub (hs baseline)]
  refine tsum_congr fun k ↦ ?_
  simp [selector_digit, add_div]

theorem selector_family {ι : Type} (a : ι → ℕ → Prop)
    (hm : ∀ S : Set ι, S.Finite → ∀ i ∈ S, ∃ᶠ k in atTop,
      a i k ∧ ∀ j ∈ S, j ≠ i → ¬ a j k) :
    let y := fun i ↦ primeReading (selector (a i))
    AlgebraicIndependent ℚ (fun i ↦ y i - primeReading baseline) ∧
      (∀ i, Liouville (y i - primeReading baseline)) ∧
      ∀ i j, i ≠ j → Liouville (y i - y j) := by
  classical
  have hs (i m) (h : m ∉ Set.range pairSlot) : switched (a i) m = 0 := by simp [switched, h]
  have hl := supported_grid pairSlot_rapid (fun i ↦ switched_bit (a i)) hs (by
    intro S hS i hi
    exact (hm S hS i hi).mono fun k h ↦
      ⟨by simp [switched_pair, h.1], fun j hj hji ↦ by simp [switched_pair, h.2 j hj hji]⟩)
  have he (i j) : primeReading (selector (a i)) - primeReading (selector (a j)) =
      binaryTail (switched (a i)) 0 - binaryTail (switched (a j)) 0 := by
    rw [← selector_difference, ← selector_difference]
    ring
  dsimp only
  simp_rw [selector_difference, he]
  exact hl

theorem member_difference (i : ℕ) :
    primeReading (member i) - primeReading baseline =
      binaryTail (switched (fun k ↦ k.unpair.1 = i)) 0 := selector_difference _

theorem primeDeletionLaw_proof : primeDeletionLaw := by
  refine ⟨baseline, member, selector_sparse _, fun i ↦ selector_sparse _, ?_⟩
  refine selector_family (fun i k ↦ k.unpair.1 = i) ?_
  intro S _ i _
  rw [frequently_atTop]
  intro n
  refine ⟨i.pair n, Nat.right_le_pair i n, by simp, ?_⟩
  intro j _ hj
  simp [Ne.symm hj]

end RokickiConstant.SparseDeletion
