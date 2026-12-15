/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapCoverTargets

/-! # A positive-density set has many starts with several nearby returns -/

open Finset
namespace RokickiConstant.GapCarry

private theorem overlap_lt {I : Finset ℕ} {i j u : ℕ} (hj : j ∈ I) (h : i < j) (hu : j ≤ u) :
    (I ∩ Ioc j u).card < (I ∩ Ioc i u).card := by
  apply card_lt_card
  refine ⟨inter_subset_inter (Subset.refl _) (Ioc_subset_Ioc (le_of_lt h) le_rfl),?_⟩
  intro hs
  have := hs (mem_inter.mpr ⟨hj,mem_Ioc.mpr ⟨h,hu⟩⟩)
  exact (lt_irrefl _) (mem_Ioc.mp (mem_inter.mp this).2).1

/-- Encode a translate by its endpoint and its rank among overlapping translates. -/
theorem few_returns {I : Finset ℕ} {N h : ℕ} (hi : I ⊆ Ico N (2*N))
    (hh : h ≤ N) (k : ℕ) :
    ((I.filter fun i ↦ (I ∩ Ioc i (i+h)).card < k).card * (h+1)) ≤ 3*N*k := by
  rw [← card_range (n := h+1), ← card_product, ← card_range (n := 3*N),
    ← card_range (n := k), ← card_product]
  refine card_le_card_of_injOn
    (fun x : ℕ × ℕ ↦ (x.1+x.2,(I ∩ Ioc x.1 (x.1+x.2)).card)) ?_ ?_
  · rintro ⟨i,u⟩ hm
    simp only [mem_coe,mem_product,mem_filter,card_range,mem_range] at hm ⊢
    have := (mem_Ico.mp (hi hm.1.1)).2
    refine ⟨by omega, lt_of_le_of_lt (card_le_card ?_) hm.1.2⟩
    exact inter_subset_inter (Subset.refl _) (Ioc_subset_Ioc le_rfl (by omega))
  · rintro ⟨i,u⟩ hm ⟨j,v⟩ hn he
    simp only [mem_coe,mem_product,mem_filter,card_range,mem_range,Prod.mk.injEq] at hm hn he ⊢
    have hu := he.2
    rw [he.1] at hu
    rcases lt_trichotomy i j with hij | rfl | hji
    · have := overlap_lt hn.1.1 hij (Nat.le_add_right j v)
      omega
    · omega
    · have := overlap_lt hm.1.1 hji (show i ≤ j+v by omega)
      omega

/-- Enumerate any k of the forward return times as a subset of a fixed finite type. -/
theorem many_returns {I : Finset ℕ} {i h k : ℕ} (hm : k ≤ (I ∩ Ioc i (i+h)).card) :
    ∃ J ∈ powersetCard k (univ : Finset (Fin h)), ∀ j ∈ J, i+(j.val+1) ∈ I := by
  let S := univ.filter fun j : Fin h ↦ i+(j.val+1) ∈ I
  have hs : (I ∩ Ioc i (i+h)).card ≤ S.card := by
    have ht : I ∩ Ioc i (i+h) ⊆ S.image (fun j ↦ i+(j.val+1)) := by
      intro x hx
      obtain ⟨hx,hb⟩ := mem_inter.mp hx
      rw [mem_Ioc] at hb
      let j : Fin h := ⟨x-i-1,by omega⟩
      have he : i+(j.val+1) = x := by unfold j; simp; omega
      exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,he.symm ▸ hx⟩,he⟩
    exact (card_le_card ht).trans card_image_le
  obtain ⟨J,hj,hc⟩ := exists_subset_card_eq (hm.trans hs)
  exact ⟨J,mem_powersetCard.mpr ⟨subset_univ _,hc⟩,fun _ hx ↦ (mem_filter.mp (hj hx)).2⟩

end RokickiConstant.GapCarry
