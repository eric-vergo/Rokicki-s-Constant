/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapPredictiveTargets
import research.GapWordShannon
import research.GapWordGrid

/-! # The conditional information of pooled two-gap observations -/

open Filter Finset Real
namespace RokickiConstant.GapCarry

theorem cost_of_decode {α β : Type} [DecidableEq α] [DecidableEq β] (I : Finset ℕ)
    (Y : ℕ → α) (Z : ℕ → β) (h : ∀ i ∈ I, ∀ j ∈ I, Z i = Z j → Y i = Y j) :
    sampleCost I Y ≤ sampleCost I Z := by
  rw [sampleCost_eq I Z]
  exact sampleCost_cross Y Z (observedMass I Z) h (fun _ hj ↦ observedMass_pos hj)
    (observedMass_sum ..)

private theorem cost_joint {α β : Type} [DecidableEq α] [DecidableEq β]
    (I : Finset ℕ) (X : ℕ → α) (Y : ℕ → β) :
    sampleCost I (fun i ↦ (X i,Y i)) ≤ sampleCost I X + sampleCost I Y := by
  let Z (i : ℕ) := (X i,Y i)
  let q (z : α × β) := observedMass I X z.1 * observedMass I Y z.2
  have hq (i) (hi : i ∈ I) : 0 < q (Z i) :=
    mul_pos (observedMass_pos (mem_image_of_mem X hi)) (observedMass_pos (mem_image_of_mem Y hi))
  have hq' (z) (hz : z ∈ I.image Z) : 0 < q z := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact hq i hi
  have hs : I.image Z ⊆ I.image X ×ˢ I.image Y := image_subset_iff.mpr fun _ hi ↦
    mem_product.mpr ⟨mem_image_of_mem X hi,mem_image_of_mem Y hi⟩
  have ht : ∑ z ∈ I.image Z, q z ≤ 1 := by
    refine (sum_le_sum_of_subset_of_nonneg hs fun _ _ _ ↦
      mul_nonneg (observedMass_nonneg ..) (observedMass_nonneg ..)).trans ?_
    rw [sum_product]
    simp only [← mul_sum,← sum_mul]
    exact (mul_le_of_le_one_right (sum_nonneg fun _ _ ↦ observedMass_nonneg ..)
      (observedMass_sum ..)).trans (observedMass_sum ..)
  refine (sampleCost_cross Z Z q (fun _ _ _ _ h ↦ h) hq' ht).trans_eq ?_
  rw [sampleCost_eq,sampleCost_eq,← sum_add_distrib]
  exact sum_congr rfl fun _ hi ↦ by
    unfold q Z
    rw [log_mul (observedMass_pos (mem_image_of_mem X hi)).ne'
      (observedMass_pos (mem_image_of_mem Y hi)).ne', neg_add]

theorem label_extension {L n m : ℕ} (hn : L ≤ n) (hm : L ≤ m)
    (he : pastLabel L n = pastLabel L m) :
    pastLabel L (n+2) = pastLabel L (m+2) ↔
      blockNumerator n 2 ≡ blockNumerator m 2 [MOD 2^L] := by
  have hu := pastLabel_add hn 2
  have hv := pastLabel_add hm 2
  rw [he] at hu
  constructor
  · intro h
    rw [h] at hu
    exact Nat.ModEq.add_left_cancel' _ (hu.symm.trans hv)
  · intro h
    have hh := (hu.trans (h.add_left _)).trans hv.symm
    simpa only [Nat.ModEq,pastLabel,signature,Nat.mod_mod] using hh

private theorem innovations_iff {L h i j : ℕ} (hi : L+2 ≤ i) (hj : L+2 ≤ j)
    (he : pastLabel L (i-2) = pastLabel L (j-2)) :
    foldedInnovations L h i = foldedInnovations L h j ↔
      signatureWord L 2 h i = signatureWord L 2 h j := by
  have he' (k : ℕ) (hh : pastLabel L (i+2*k-2) = pastLabel L (j+2*k-2)) :
      pastLabel L (i+2*k) = pastLabel L (j+2*k) ↔
        innovation k i % 2^L = innovation k j % 2^L := by
    have H := label_extension (by omega : L ≤ i+2*k-2) (by omega : L ≤ j+2*k-2) hh
    rw [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)] at H
    exact H
  constructor
  · intro hu
    have H (k : ℕ) (hk : k ≤ h) : pastLabel L (i+2*k) = pastLabel L (j+2*k) := by
      induction k with
      | zero => exact (he' 0 he).mpr (congrFun hu 0)
      | succ k ih =>
        exact (he' (k+1) (by simpa [Nat.mul_succ,← add_assoc] using ih (by omega))).mpr
          (congrFun hu ⟨k+1,by omega⟩)
    exact funext fun k ↦ H _ (Nat.le_of_lt_succ k.isLt)
  · intro hu
    funext k
    refine (he' k.val ?_).mp (congrFun hu k)
    rcases k with ⟨_|k,hk⟩
    · exact he
    · simpa [signatureWord,Nat.mul_succ,← add_assoc] using congrFun hu ⟨k,by omega⟩

theorem predictiveLaw_proof : predictiveLaw := by
  intro L h I hi
  let X i := pastLabel L (i-2)
  let F i := (X i,foldedInnovations L h i)
  let W i := (X i,signatureWord L 2 h i)
  have he (i) (hu : i ∈ I) (j) (hv : j ∈ I) : F i = F j ↔ W i = W j := by
    simp only [F,W,Prod.mk.injEq]
    exact and_congr_right fun hh ↦ innovations_iff (hi i hu) (hi j hv) hh
  exact ⟨congrArg (· - sampleCost I X) (le_antisymm
      (cost_of_decode I F W (fun _ h₁ _ h₂ ↦ (he _ h₁ _ h₂).mpr))
      (cost_of_decode I W F (fun _ h₁ _ h₂ ↦ (he _ h₁ _ h₂).mp))),
    sub_le_iff_le_add'.mpr (cost_joint I X (signatureWord L 2 h))⟩

theorem predictiveCriterion_proof : predictiveCriterion := by
  intro h
  apply wordShannonCriterion_proof
  intro ε he H
  refine ((h ε he H).and_eventually (eventually_ge_atTop 4)).mono ?_
  rintro N ⟨⟨L,k,hL,hk,I,hi,hI,ht⟩,hn⟩
  obtain ⟨ha,hb⟩ := predictiveLaw_proof L k I (fun i h ↦
    by have := (mem_Ico.mp (hi h)).1; omega)
  exact ⟨L,2,k,hL,by decide,hk,I,hi,hI,ht.trans (ha.le.trans hb)⟩

end RokickiConstant.GapCarry
