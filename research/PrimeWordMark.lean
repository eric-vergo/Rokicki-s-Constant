/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeWordShellTargets

/-! # Neighborhood cost depends on boundary size -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Words
open Switch Template

def boundary (B : Finset ℕ) := B.filter fun i ↦ i-1 ∉ B ∨ i+1 ∉ B

def marked (B : Finset ℕ) (L : ℕ) := B.biUnion fun i ↦ Icc (i-L) (i+L)

theorem mark {B : Finset ℕ} {i j L : ℕ} (hi : i ∈ B) (hl : i ≤ j+L) (hr : j ≤ i+L) :
    j ∈ marked B L :=
  mem_biUnion.mpr ⟨i,hi,mem_Icc.mpr (by omega)⟩

private theorem cover (B : Finset ℕ) (L : ℕ) :
    marked B L ⊆ B ∪ marked (boundary B) L := by
  intro j hj
  by_cases hj' : j ∈ B
  · exact mem_union_left _ hj'
  obtain ⟨i,hi,hij⟩ := mem_biUnion.mp hj
  rw [mem_Icc] at hij
  obtain ⟨x,hx,hm⟩ := exists_min_image B (fun x ↦ (x-j)+(j-x)) ⟨i,hi⟩
  have hne : x ≠ j := ne_of_mem_of_not_mem hx hj'
  have h₁ := hm i hi
  apply mem_union_right
  refine mark (i := x) (mem_filter.mpr ⟨hx,?_⟩) (by omega) (by omega)
  rcases hne.lt_or_gt with h|h
  · exact Or.inr fun h' ↦ by have := hm _ h'; omega
  · exact Or.inl fun h' ↦ by have := hm _ h'; omega

theorem card_marked (B : Finset ℕ) (L : ℕ) :
    (marked B L).card ≤ B.card + (boundary B).card * (2*L+1) := by
  refine (card_le_card (cover B L)).trans ((card_union_le _ _).trans ?_)
  apply Nat.add_le_add_left
  refine card_biUnion_le.trans ?_
  simpa using sum_le_card_nsmul (boundary B) (fun i ↦ (Icc (i-L) (i+L)).card)
    (2*L+1) (fun i _ ↦ by rw [Nat.card_Icc]; omega)

theorem cost_le (B : Finset ℕ) (L : ℕ) :
    (marked B L).card ≤ B.card * (2*L+1) := by
  refine card_biUnion_le.trans ?_
  simpa using sum_le_card_nsmul B (fun i ↦ (Icc (i-L) (i+L)).card)
    (2*L+1) (fun i _ ↦ by rw [Nat.card_Icc]; omega)

end RokickiConstant.MarkedMoments.Lag.Words
