/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.FreeOffsetTargets

/-! # Four possible words suffice if intermediate primes may be skipped -/

open Real Finset

namespace RokickiConstant.GapWords

private theorem constant_subword (j : ℕ) (w : Word (j - 1 + j)) :
    ∃ b : Bit, ∃ f : Fin (j - 1) ↪o Fin (j - 1 + j), ∀ i, w (f i) = b := by
  let A := univ.filter fun i ↦ w i = 0
  have h : ∃ b : Bit, ∃ B : Finset (Fin (j - 1 + j)), j - 1 ≤ B.card ∧ ∀ i ∈ B, w i = b := by
    by_cases ha : j - 1 ≤ A.card
    · exact ⟨0, A, ha, fun _ hi ↦ (mem_filter.mp hi).2⟩
    refine ⟨1, Aᶜ, ?_, ?_⟩
    · rw [card_compl, Fintype.card_fin]
      omega
    intro i hi
    have hi' : w i ≠ 0 := fun he ↦ mem_compl.mp hi (mem_filter.mpr ⟨mem_univ _, he⟩)
    exact (show ∀ a : Bit, a ≠ 0 → a = 1 by decide) _ hi'
  obtain ⟨b, B, hb, hw⟩ := h
  obtain ⟨C, hc, hcard⟩ := exists_subset_card_eq hb
  exact ⟨b, C.orderEmbOfFin hcard, fun i ↦ hw _ (hc (orderEmbOfFin_mem _ _ i))⟩

/-- The first digit and a constant subsequence of successors give a
four-color code at each retained start. -/
theorem four_color_skip_bound (d : ℕ → Bit) (j : ℕ) (S : Finset ℕ) :
    (S.card : ℝ) ^ 2 ≤ 4 * pairCount S (skipMatch d j j) := by
  choose b f hf using fun m ↦ constant_subword j (block d (j - 1 + j) (m + 1))
  let code (m : ℕ) := (d m, b m)
  have hc : (Fintype.card (Bit × Bit) : ℝ) = 4 := by norm_num [Fintype.card_prod, ZMod.card]
  rw [← hc]
  apply card_sq_le_pairCount code
  intro m _ n _ he
  obtain ⟨hm, hn⟩ := Prod.mk.inj he
  exact ⟨hm, f m, f n, fun i ↦ (hf m i).trans (hn.trans (hf n i).symm)⟩

theorem freeOffsetLaw_proof : freeOffsetLaw := by
  intro j S hs
  have he := pairCount_mono (R := skipMatch (fun i ↦ (rokickiDigit i : Bit)) j j)
    (T := skippedMatch j) (Subset.rfl : S ⊆ S)
    (fun m hm n hn ↦ skippedMatch_of_skipMatch (hs m hm) (hs n hn))
  have hb := four_color_skip_bound (fun i ↦ (rokickiDigit i : Bit)) j S
  linarith [pairCount_le_stripPairs j S (skippedMatch j)]

end RokickiConstant.GapWords

#print axioms RokickiConstant.GapWords.freeOffsetLaw_proof
