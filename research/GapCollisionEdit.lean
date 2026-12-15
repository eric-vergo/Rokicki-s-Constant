/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapPacketCollisionTargets

/-! # Collision sensitivity to edited labels -/

open Finset
namespace RokickiConstant.GapCarry

theorem collision_pair_count (I : Finset ℕ) (Y : ℕ → ℕ) :
    classCollision I Y =
      (∑ i ∈ I, ((I.filter fun j ↦ Y j = Y i).card:ℝ))/I.card := by
  unfold classCollision
  congr 1
  rw [← sum_fiberwise_of_maps_to (s := I) (g := Y) (t := I.image Y)
    (fun _ hi ↦ mem_image_of_mem _ hi)]
  refine sum_congr rfl fun j _ ↦ ?_
  have he (i) (hi : i ∈ I.filter fun i ↦ Y i = j) :
      ((I.filter fun n ↦ Y n = Y i).card:ℝ) = (I.filter fun n ↦ Y n = j).card := by
    rw [(mem_filter.mp hi).2]
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul,sq]

private theorem class_edit (I : Finset ℕ) (X Y : ℕ → ℕ) :
    classCollision I X ≤ classCollision I Y + 2*(I.filter fun i ↦ X i ≠ Y i).card := by
  rcases I.eq_empty_or_nonempty with rfl | hi
  · simp [classCollision]
  let D := I.filter fun i ↦ X i ≠ Y i
  let c (Z : ℕ → ℕ) (i : ℕ) := ((I.filter fun j ↦ Z j = Z i).card:ℝ)
  have h (i) (_ : i ∈ I) :
      c X i ≤ c Y i + D.card + (if X i ≠ Y i then (I.card:ℝ) else 0) := by
    split
    · exact (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans
        (le_add_of_nonneg_left (by unfold c; positivity))
    · rename_i he
      have hs : (I.filter fun j ↦ X j = X i) ⊆ (I.filter fun j ↦ Y j = Y i) ∪ D := by
        intro j hj
        obtain ⟨hj,hy⟩ := mem_filter.mp hj
        by_cases h : X j = Y j
        · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hj,h ▸ hy.trans (not_not.mp he)⟩))
        exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hj,h⟩))
      rw [add_zero]
      unfold c
      exact_mod_cast (card_le_card hs).trans (card_union_le _ _)
  have hs := sum_le_sum h
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,
    nsmul_eq_mul] at hs
  rw [collision_pair_count,collision_pair_count]
  have hp : 0 < (I.card:ℝ) := by exact_mod_cast card_pos.mpr hi
  rw [div_le_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne']
  unfold c D at hs
  linarith

theorem collision_edit {N t : ℕ} (ht : 0 < t) (X Y : ℕ → ℕ) :
    |(∑ r ∈ range t, classCollision ((Ico N (2*N)).filter fun i ↦ i%t = r) X)/N -
      (∑ r ∈ range t, classCollision ((Ico N (2*N)).filter fun i ↦ i%t = r) Y)/N| ≤
      2*((Ico N (2*N)).filter fun i ↦ X i ≠ Y i).card / (N:ℝ) := by
  let I := Ico N (2*N)
  let J (r : ℕ) := I.filter fun i ↦ i%t = r
  let F (X : ℕ → ℕ) := ∑ r ∈ range t, classCollision (J r) X
  have h (X Y : ℕ → ℕ) : F X - F Y ≤ 2*((I.filter fun i ↦ X i ≠ Y i).card:ℝ) := by
    have hm : ∑ r ∈ range t, ((J r).filter fun i ↦ X i ≠ Y i).card =
        (I.filter fun i ↦ X i ≠ Y i).card := by
      rw [card_eq_sum_card_fiberwise (s := I.filter fun i ↦ X i ≠ Y i)
        (t := range t) (f := fun i ↦ i%t) (fun _ _ ↦ mem_range.mpr (Nat.mod_lt _ ht))]
      simp [J,filter_filter,and_comm]
    have ha := sum_le_sum (s := range t) fun r _ ↦ class_edit (J r) X Y
    rw [sum_add_distrib,← mul_sum,← Nat.cast_sum,hm] at ha
    unfold F
    linarith
  rw [← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  have hs := h Y X
  simp_rw [ne_comm (a := Y _)] at hs
  exact abs_le.mpr ⟨by unfold F J I at *; linarith,h X Y⟩

end RokickiConstant.GapCarry
