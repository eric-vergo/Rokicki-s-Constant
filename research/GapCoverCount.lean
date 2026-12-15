/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapCoverCode
import research.GapPacketPairs

/-! # Counting the prime offset tuples for repeated visits to a cover -/

open Finset
namespace RokickiConstant.GapCarry
open ErdosTailOrbit

open Classical in
theorem image_cover_bound {α β γ : Type} [DecidableEq γ] (I : Finset α) (T : Finset β)
    (f : α → γ) (P : α → β → Prop) (hc : ∀ i ∈ I, ∃ t ∈ T, P i t) (B : ℝ)
    (hb : ∀ t ∈ T, (((I.filter fun i ↦ P i t).image f).card:ℝ) ≤ B) :
    ((I.image f).card:ℝ) ≤ T.card*B := by
  let S t := (I.filter fun i ↦ P i t).image f
  have hs : I.image f ⊆ T.biUnion S := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨t,ht,hp⟩ := hc i hi
    exact mem_biUnion.mpr ⟨t,ht,mem_image_of_mem _ (mem_filter.mpr ⟨hi,hp⟩)⟩
  refine (Nat.cast_le.mpr ((card_le_card hs).trans (card_biUnion_le ..))).trans ?_
  rw [Nat.cast_sum]
  exact (sum_le_sum hb).trans_eq (by simp)

private theorem num_cover {I : Finset ℕ} {T : Finset ℝ} {r u : ℝ} (hr : 0 ≤ r)
    (hu : ∀ i ∈ I, |gapTail i - u| ≤ r) {j h : ℕ} (hj : j ≤ h)
    (hv : ∀ i ∈ I, ∃ t ∈ T, |gapTail (i+j) - t| ≤ r) :
    ((I.image fun i ↦ blockNumerator i j).card:ℝ) ≤ T.card*((2*(2^h+1)+1)*(r+1)) := by
  refine image_cover_bound I T (fun i ↦ blockNumerator i j) (fun i t ↦ |gapTail (i+j)-t| ≤ r) hv _ ?_
  intro t _
  refine (card_of_close (x := 2*(2^j+1)*r) (by positivity) ?_).trans ?_
  · intro a ha b hb
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hb
    obtain ⟨hi,hi'⟩ := mem_filter.mp hi
    obtain ⟨hn,hn'⟩ := mem_filter.mp hn
    have h₀ := sub_le_sub (abs_le.mp (hu i hi)).2 (abs_le.mp (hu n hn)).1
    linarith only [blockNumerator_add_gapTail i j, blockNumerator_add_gapTail n j,
      mul_le_mul_of_nonneg_left h₀ (by positivity : (0:ℝ) ≤ 2^j),
      (abs_le.mp hi').1, (abs_le.mp hn').2]
  · have hp := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) hj
    linarith [mul_le_mul_of_nonneg_right hp hr,show 0 ≤ (2:ℝ)^h by positivity]

theorem cover_tuple_count {h H : ℕ} (J : Finset (Fin h)) (I : Finset ℕ) (T : Finset ℝ)
    {r : ℝ} (hr : 0 ≤ r) (hb : ∀ i ∈ I, primeOffset i h ≤ H)
    (hu : ∀ i ∈ I, ∃ t ∈ T, |gapTail i - t| ≤ r)
    (hv : ∀ i ∈ I, ∀ j ∈ J, ∃ t ∈ T, |gapTail (i+(j.val+1)) - t| ≤ r) :
    ((I.image (packetTuple h)).card:ℝ) ≤
      T.card * ((T.card*((2*(2^h+1)+1)*(r+1)))^J.card * ((H:ℝ)+1)^(h-J.card)) := by
  refine image_cover_bound I T (packetTuple h) (fun i t ↦ |gapTail i - t| ≤ r) hu _ ?_
  intro u _
  apply mixed_tuple_count J _ (fun _ hi ↦ hb _ (mem_filter.mp hi).1)
  intro j hj
  exact num_cover hr (fun _ hi ↦ (mem_filter.mp hi).2) j.isLt
    (fun _ hi ↦ hv _ (mem_filter.mp hi).1 _ hj)

end RokickiConstant.GapCarry
