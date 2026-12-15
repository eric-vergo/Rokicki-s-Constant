/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapPacketSieve

/-! # Charging each distinct positive difference at most once -/

open Finset
namespace RokickiConstant.GapCarry
open PrimeTupleSelberg

theorem difference_budget (T : Finset ℕ) :
    2*(differences T).card ≤ T.card*T.card-T.card := by
  let A := T.offDiag.filter fun p ↦ p.2 < p.1
  have hs : differences T ⊆ A.image (fun p ↦ p.1-p.2) := by
    intro d hd
    have hp := difference_pos hd
    obtain ⟨⟨a,b⟩,hab,he⟩ := mem_image.mp (mem_erase.mp hd).2
    change a-b=d at he
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    have ht : b < a := by omega
    exact mem_image.mpr ⟨(a,b),mem_filter.mpr
      ⟨mem_offDiag.mpr ⟨ha,hb,ht.ne'⟩,ht⟩,he⟩
  have hd : Disjoint A (A.image Prod.swap) := by
    apply disjoint_left.mpr
    intro a ha hb
    obtain ⟨b,hbb,rfl⟩ := mem_image.mp hb
    exact (mem_filter.mp ha).2.not_ge (mem_filter.mp hbb).2.le
  have hu : A ∪ A.image Prod.swap ⊆ T.offDiag := by
    intro a ha
    rcases mem_union.mp ha with h|h
    · exact (mem_filter.mp h).1
    obtain ⟨⟨a,b⟩,hh,rfl⟩ := mem_image.mp h
    obtain ⟨ha,hb,he⟩ := mem_offDiag.mp (mem_filter.mp hh).1
    exact mem_offDiag.mpr ⟨hb,ha,he.symm⟩
  have hv := card_le_card hu
  rw [card_union_of_disjoint hd,card_image_of_injective _ Prod.swap_injective,
    offDiag_card] at hv
  rw [two_mul]
  exact (Nat.add_le_add ((card_le_card hs).trans card_image_le)
    ((card_le_card hs).trans card_image_le)).trans hv

theorem ordered_loss {i h H : ℕ} {v : ℝ} (hv : 1 ≤ v)
    (hb : primeOffset i h ≤ H) (hc : controlled h H (v^2) i) :
    ∏ d ∈ differences (packetTuple h i), tripleLoss d ≤ v^(h*(h+1)) := by
  have hh : 2*(differences (packetTuple h i)).card ≤ h*(h+1) := by
    have ht := difference_budget (packetTuple h i)
    rw [packetTuple_card,add_mul,one_mul,Nat.add_sub_cancel] at ht
    exact ht
  refine le_trans ?_ (pow_le_pow_right₀ hv hh)
  rw [pow_mul,← prod_const]
  refine prod_le_prod₀ (fun _ hd ↦ zero_le_one.trans (one_le_tripleLoss (difference_pos hd))) ?_
  intro d hd
  by_contra! hl
  have hp := difference_pos hd
  obtain ⟨⟨a,b⟩,hab,he⟩ := mem_image.mp (mem_erase.mp hd).2
  change a-b=d at he
  obtain ⟨ha,hb'⟩ := mem_product.mp hab
  have ha' := packetTuple_prime i h a ha
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hb'
  obtain ⟨l,hl',rfl⟩ := mem_image.mp ha
  have hu := ((offset_mono i).monotone (Nat.le_of_lt_succ (mem_range.mp hl'))).trans hb
  apply hc j hj
  refine ⟨d,mem_Ioc.mpr ⟨hp,by omega⟩,hl,?_⟩
  rw [← offset_add,add_assoc,show primeOffset i j+d=primeOffset i l by omega]
  exact ha'

end RokickiConstant.GapCarry
