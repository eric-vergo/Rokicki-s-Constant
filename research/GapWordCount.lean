/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapWordGrid
import research.GapCoverCount

/-! # Counting prime tuples on prescribed signature-word returns -/

open Finset
namespace RokickiConstant.GapCarry

private theorem residue_count {I : Finset ℕ} {L t B H k a b : ℕ}
    (ht : t ≤ B) (hh : H ≤ k*2^L) (hi : ∀ i ∈ I, L ≤ i)
    (hb : ∀ i ∈ I, primeOffset i B ≤ H)
    (ha : ∀ i ∈ I, pastLabel L i = a) (he : ∀ i ∈ I, pastLabel L (i+t) = b) :
    (I.image fun i ↦ blockNumerator i t).card ≤ 2^B*k+1 := by
  rw [← card_range (n := 2^B*k+1)]
  refine card_le_card_of_injOn (fun u ↦ u/2^L) ?_ ?_
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    apply mem_range.mpr
    rw [Nat.div_lt_iff_lt_mul (by positivity),Nat.add_mul,Nat.one_mul,mul_assoc]
    exact lt_of_le_of_lt ((numerator_offset_bound i t).trans (Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide) ht)
      (((offset_mono i).monotone ht).trans ((hb i hi).trans hh)))) (by simp)
  · intro x hx y hy hq
    obtain ⟨i,hi₁,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hi₂,rfl⟩ := mem_image.mp hy
    have h₁ := pastLabel_add (hi i hi₁) t
    have h₂ := pastLabel_add (hi j hi₂) t
    rw [ha i hi₁,he i hi₁] at h₁
    rw [ha j hi₂,he j hi₂] at h₂
    have hm := Nat.ModEq.add_left_cancel' _ (h₁.symm.trans h₂)
    unfold Nat.ModEq at hm
    change blockNumerator i t / 2^L = blockNumerator j t / 2^L at hq
    exact (Nat.mod_add_div _ (2^L)).symm.trans (by rw [hm,hq,Nat.mod_add_div])

theorem word_tuple_count {L d h q H k A : ℕ} {J : Finset (Fin H)}
    (hd : 0 < d) (hj : J ∈ separatedReturns H d h q) (I : Finset ℕ)
    (S : Finset (Fin (h+1) → ℕ)) (ha : A ≤ k*2^L) (hi : ∀ i ∈ I, L ≤ i)
    (hb : ∀ i ∈ I, primeOffset i (H+d*h) ≤ A)
    (hu : ∀ i ∈ I, signatureWord L d h i ∈ S)
    (hv : ∀ i ∈ I, ∀ j ∈ J, signatureWord L d h (i+(j.val+1)) ∈ S) :
    ((I.image (packetTuple (H+d*h))).card:ℝ) ≤ (S.card:ℝ)^(q+1) *
      ((2^(H+d*h)*(k:ℝ)+1)^(q*(h+1)) * ((A:ℝ)+1)^(H+d*h-q*(h+1))) := by
  classical
  let T := S ×ˢ Fintype.piFinset fun _ : J ↦ S
  have hc : T.card = S.card^(q+1) := by
    simp [T,Fintype.card_piFinset,(mem_powersetCard.mp (mem_filter.mp hj).1).2,pow_succ']
  rw [← Nat.cast_pow,← hc]
  let F i := (signatureWord L d h i,fun j : J ↦ signatureWord L d h (i+(j.val.val+1)))
  refine image_cover_bound I T _ (fun i t ↦ F i = t)
    (fun i hx ↦ ⟨_,mem_product.mpr ⟨hu i hx,Fintype.mem_piFinset.mpr
      (fun j ↦ hv _ hx _ j.property)⟩,rfl⟩) _ ?_
  intro t _
  have H₀ : ∀ I' ⊆ I, (∀ i ∈ I', F i = t) →
      ((I'.image (packetTuple (H+d*h))).card:ℝ) ≤
      (2^(H+d*h)*(k:ℝ)+1)^(q*(h+1)) * ((A:ℝ)+1)^(H+d*h-q*(h+1)) := by
    intro I' hs hf
    rw [← return_card hd hj]
    refine mixed_tuple_count _ _ (fun _ hx ↦ hb _ (hs hx)) ?_
    intro u hu'
    obtain ⟨⟨j,v⟩,hj',rfl⟩ := mem_image.mp hu'
    have hj' := (mem_product.mp hj').1
    norm_cast
    refine residue_count (returnIndex d h (j,v)).isLt ha
      (fun _ hx ↦ hi _ (hs hx)) (fun _ hx ↦ hb _ (hs hx))
      (a := t.1 0) (b := t.2 ⟨j,hj'⟩ v) ?_ ?_
    · intro i hx
      rw [← hf i hx]
      simp [F,signatureWord]
    · intro i hx
      rw [← hf i hx]
      simp only [F,signatureWord,returnIndex]
      congr 1
      omega
  let _ : DecidablePred (fun i ↦ F i = t) := fun _ ↦ Classical.propDecidable _
  exact H₀ (I.filter fun i ↦ F i = t) (filter_subset _ _) (fun _ hx ↦ (mem_filter.mp hx).2)

end RokickiConstant.GapCarry
