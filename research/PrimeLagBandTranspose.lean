/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagBandSlotsTargets

/-! # Exchanging prime and slot indices in a truncated product -/

open Finset Real
namespace RokickiConstant.MarkedMoments.Lag.Band

theorem truncated_subtype (B : Finset ℕ) (L i : ℕ) :
    truncated B L i = ∑ s : Finset ↥B, if s.card ≤ L then
      ∏ p ∈ s, localTerm p.val i else 0 := by
  rw [truncated,← sum_filter]
  let E := Function.Embedding.subtype (fun p ↦ p ∈ B)
  refine sum_bij' (fun s _ ↦ s.subtype (· ∈ B)) (fun t _ ↦ t.map E) ?_ ?_ ?_ ?_ ?_
  · intro s hs
    obtain ⟨hb,hL⟩ := mem_filter.mp hs
    exact mem_filter.mpr ⟨mem_univ _,by rw [card_subtype]; exact (card_filter_le ..).trans hL⟩
  · intro t ht
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_,by rw [card_map]; exact (mem_filter.mp ht).2⟩
    intro p hp
    obtain ⟨q,_,rfl⟩ := mem_map.mp hp
    exact q.property
  · intro s hs
    have hh := mem_powerset.mp (mem_filter.mp hs).1
    ext p
    constructor
    · intro hp
      obtain ⟨q,hq,rfl⟩ := mem_map.mp hp
      exact mem_subtype.mp hq
    exact fun hp ↦ mem_map.mpr ⟨⟨p,hh hp⟩,mem_subtype.mpr hp,rfl⟩
  · intro t _
    ext p
    rw [mem_subtype]
    change E p ∈ t.map E ↔ p ∈ t
    exact mem_map' E
  intro s hs
  have hh := mem_powerset.mp (mem_filter.mp hs).1
  rw [prod_subtype_eq_prod_filter (fun p ↦ localTerm p i),
    filter_true_of_mem (fun _ hp ↦ hh hp)]

def transpose {α β : Type} [Fintype α] [DecidableEq β] (s : α → Finset β) (p : β) :=
  univ.filter fun i ↦ p ∈ s i

@[simp] theorem transpose_twice {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (s : α → Finset β) : transpose (transpose s) = s := by
  ext i p
  simp [transpose]

theorem transpose_test (B : Finset ℕ) (L : ℕ) (v : Fin 4 → ℕ) :
    ∏ i, truncated B L (v i) =
      ∑ t ∈ retained B L, ∏ p : ↥B, ∏ i ∈ t p, localTerm p.val (v i) := by
  simp_rw [truncated_subtype]
  rw [Fintype.prod_sum]
  simp_rw [prod_ite_zero]
  rw [retained,sum_filter]
  refine sum_bij' (fun s _ ↦ transpose s) (fun t _ ↦ transpose t)
    (fun _ _ ↦ mem_univ _) (fun _ _ ↦ mem_univ _)
    (fun _ _ ↦ transpose_twice _) (fun _ _ ↦ transpose_twice _) ?_
  intro s _
  have h (i : Fin 4) : #{p | i ∈ transpose s p} = (s i).card := by
    change (transpose (transpose s) i).card = _
    rw [transpose_twice]
  simp only [h,mem_univ,forall_const]
  congr 1
  simp only [transpose,prod_filter]
  rw [prod_comm]
  simp only [← prod_filter,filter_mem_eq_inter,univ_inter]

end RokickiConstant.MarkedMoments.Lag.Band
