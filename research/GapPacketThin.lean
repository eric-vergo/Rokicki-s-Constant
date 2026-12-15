/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapPacketUniform

/-! # Any small set of fixed-length packet integers carries small shell mass -/

open Filter Finset Real
namespace RokickiConstant.GapCarry

theorem thinPacketLaw_proof : thinPacketLaw := by
  classical
  intro h hh ε hε
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  have he : 0 < ε/3 := by positivity
  obtain ⟨K,hK,hb⟩ := wide_packet_rare (t+1) he
  obtain ⟨R,hR,hu⟩ := uncontrolled_rare (t+1) hK he
  obtain ⟨δ,hδ,hv⟩ := controlled_rare t hK hR he
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hb,hu,hv] with N hb' hu' hv' S hs
  let D := Ico N (2*N)
  let H := ⌊K*log N⌋₊
  let P i := blockNumerator i (t+1) ∈ S
  let A := D.filter fun i ↦ H < primeOffset i (t+1)
  let B := D.filter fun i ↦ ¬controlled (t+1) H R i
  let I := D.filter fun i ↦ P i ∧ primeOffset i (t+1) ≤ H ∧ controlled (t+1) H R i
  have hi : (I.card:ℝ) ≤ ε/3*N := hv' S I hs (filter_subset _ _)
    (fun _ h ↦ (mem_filter.mp h).2.2.1) (fun _ h ↦ (mem_filter.mp h).2.2.2)
    (fun _ h ↦ (mem_filter.mp h).2.1)
  have ht : D.filter P ⊆ A ∪ B ∪ I := by
    intro i h
    obtain ⟨hd,hp⟩ := mem_filter.mp h
    simp only [A,B,I,mem_union,mem_filter,hd,hp,true_and]
    by_cases he : H < primeOffset i (t+1)
    · exact Or.inl (Or.inl he)
    by_cases hc : controlled (t+1) H R i
    · exact Or.inr ⟨not_lt.mp he,hc⟩
    exact Or.inl (Or.inr hc)
  have hc : ((D.filter P).card:ℝ) ≤ A.card + (B.card:ℝ) + I.card := by
    exact_mod_cast (card_le_card ht).trans
      ((card_union_le _ _).trans (add_le_add (card_union_le _ _) le_rfl))
  change (A.card:ℝ) ≤ _ at hb'
  change (B.card:ℝ) ≤ _ at hu'
  change ((D.filter P).card:ℝ) ≤ _
  linarith

end RokickiConstant.GapCarry
