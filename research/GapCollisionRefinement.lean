/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapMovingPhaseTargets

/-! # The conditional collision probability increases under phase refinement -/

open Finset
namespace RokickiConstant.GapCarry
open ErdosTailOrbit

private noncomputable def score (I : Finset ℕ) (Y : ℕ → ℕ) (i : ℕ) : ℝ :=
  (2*((I.filter fun j ↦ Y j = Y i).card:ℝ) - classCollision I Y) / I.card

private theorem count_score (I S : Finset ℕ) (Y : ℕ → ℕ) (h : I.image Y ⊆ S) :
    ∑ j ∈ S, ((I.filter fun i ↦ Y i = j).card:ℝ)^2 = I.card * classCollision I Y := by
  rcases I.eq_empty_or_nonempty with rfl | hi
  · simp
  unfold classCollision
  rw [mul_div_cancel₀ _ (by exact_mod_cast (card_pos.mpr hi).ne')]
  symm
  refine sum_subset h fun j _ hj ↦ ?_
  have he : (I.filter fun i ↦ Y i = j) = ∅ := filter_eq_empty_iff.mpr fun i hi he ↦
    hj (mem_image.mpr ⟨i,hi,he⟩)
  simp [he]

private theorem score_formula {I J : Finset ℕ} (h : J ⊆ I) (Y : ℕ → ℕ) :
    ∑ i ∈ J, score I Y i =
      (2*(∑ j ∈ I.image Y, ((J.filter fun i ↦ Y i = j).card:ℝ)*
          (I.filter fun i ↦ Y i = j).card) - J.card*classCollision I Y) / I.card := by
  unfold score
  rw [← sum_div,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  rw [← sum_fiberwise_of_maps_to (s := J) (g := Y) (t := I.image Y)
    (fun _ hi ↦ mem_image_of_mem _ (h hi))]
  congr 3
  refine sum_congr rfl fun j _ ↦ ?_
  have he (i) (hi : i ∈ J.filter fun i ↦ Y i = j) :
      ((I.filter fun n ↦ Y n = Y i).card:ℝ) = (I.filter fun n ↦ Y n = j).card := by
    rw [(mem_filter.mp hi).2]
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul]

private theorem score_eq (I : Finset ℕ) (Y : ℕ → ℕ) :
    ∑ i ∈ I, score I Y i = classCollision I Y := by
  rcases I.eq_empty_or_nonempty with rfl | hi
  · simp [classCollision]
  rw [score_formula (Subset.refl _) Y]
  simp_rw [← sq]
  rw [count_score I _ Y (Subset.refl _)]
  have hp : 0 < (I.card:ℝ) := by exact_mod_cast card_pos.mpr hi
  field_simp
  ring

private theorem score_le {I J : Finset ℕ} (h : J ⊆ I) (Y : ℕ → ℕ) :
    ∑ i ∈ J, score I Y i ≤ classCollision J Y := by
  rcases J.eq_empty_or_nonempty with rfl | hj
  · simp [classCollision]
  have hi : 0 < (I.card:ℝ) := by exact_mod_cast card_pos.mpr (hj.mono h)
  have hp : 0 < (J.card:ℝ) := by exact_mod_cast card_pos.mpr hj
  let c (A : Finset ℕ) (j : ℕ) := ((A.filter fun i ↦ Y i = j).card:ℝ)
  have hb (j : ℕ) (_ : j ∈ I.image Y) :
      2*I.card*J.card*(c J j*c I j) ≤
        (I.card:ℝ)^2*(c J j)^2 + (J.card:ℝ)^2*(c I j)^2 := by
    nlinarith only [sq_nonneg (I.card*c J j-J.card*c I j)]
  have hh := sum_le_sum hb
  rw [← mul_sum,sum_add_distrib,← mul_sum,← mul_sum] at hh
  unfold c at hh
  rw [count_score _ _ Y (image_mono _ h),count_score I _ Y (Subset.refl _)] at hh
  rw [score_formula h Y,div_le_iff₀ hi]
  apply le_of_mul_le_mul_left _ (show 0 < (I.card:ℝ)*J.card by positivity)
  linarith only [hh]

theorem collisionRefinement_proof : collisionRefinement := by
  intro N s t hs ht hd
  let I := Ico N (2*N)
  let J (u r : ℕ) := I.filter fun i ↦ i%u = r
  let Y (i : ℕ) := ⌊gapTail i⌋₊
  let f i := score (J s (i%s)) Y i
  have he {u : ℕ} (hu : 0 < u) : ∑ r ∈ range u, ∑ i ∈ J u r, f i = ∑ i ∈ I, f i :=
    sum_fiberwise_of_maps_to (g := fun i ↦ i%u) (fun _ _ ↦ mem_range.mpr (Nat.mod_lt _ hu)) _
  have hf (r) (_ : r ∈ range s) : classCollision (J s r) Y = ∑ i ∈ J s r, f i := by
    rw [← score_eq]
    exact sum_congr rfl fun i hi ↦ by unfold f; rw [(mem_filter.mp hi).2]
  unfold phaseCollision
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  rw [sum_congr rfl hf,he hs,← he ht]
  refine sum_le_sum fun r _ ↦ ?_
  have hp (i) (hi : i ∈ J t r) : i%s = r%s := by
    rw [← (mem_filter.mp hi).2,Nat.mod_mod_of_dvd _ hd]
  have hu : J t r ⊆ J s (r%s) :=
    fun i hi ↦ mem_filter.mpr ⟨(mem_filter.mp hi).1,hp i hi⟩
  refine le_trans (le_of_eq ?_) (score_le hu Y)
  exact sum_congr rfl fun i hi ↦ by unfold f; rw [hp i hi]

end RokickiConstant.GapCarry
