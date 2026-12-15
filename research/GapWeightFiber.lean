/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapInnovationTargets

/-! # Conditional empirical masses on one residue fiber -/

open Finset
namespace RokickiConstant.GapCarry

private theorem empirical_inverse {G F : Finset ℕ} {q ratio : ℕ → ℝ} (Y : ℕ → ℕ)
    (hfg : F ⊆ G) (hq : ∀ i ∈ F, 0 < q (Y i))
    (hr : ∀ i ∈ F, ratio i = ((G.filter fun u ↦ Y u = Y i).card:ℝ)/(G.card*q (Y i))) :
    ∑ i ∈ F, (ratio i)⁻¹ ≤ G.card * ∑ n ∈ F.image Y, q n := by
  rw [← sum_fiberwise_of_maps_to (g := Y) (t := F.image Y)
    (fun i h ↦ mem_image_of_mem Y h),mul_sum]
  refine sum_le_sum fun n hn ↦ ?_
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hn
  let S := F.filter fun i ↦ Y i = Y j
  let U := G.filter fun i ↦ Y i = Y j
  have hu : S ⊆ U := filter_subset_filter _ hfg
  have hp : 0 < (U.card:ℝ) := by
    exact Nat.cast_pos.mpr (card_pos.mpr ⟨j,mem_filter.mpr ⟨hfg hj,rfl⟩⟩)
  have he (i) (hi : i ∈ S) : (ratio i)⁻¹ = G.card*q (Y j)/U.card := by
    rw [hr i (mem_filter.mp hi).1,(mem_filter.mp hi).2,inv_div]
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul,← mul_div_assoc,div_le_iff₀ hp,mul_comm]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hu))
    (mul_nonneg (Nat.cast_nonneg _) (hq j hj).le)

theorem conditional_inverse {J F : Finset ℕ} {q ratio : ℕ → ℝ} (Y A : ℕ → ℕ)
    (hfj : F ⊆ J) (hq : ∀ i ∈ F, 0 < q (Y i))
    (hr : ∀ i ∈ F, let G := J.filter fun u ↦ A u = A i
      ratio i = ((G.filter fun u ↦ Y u = Y i).card:ℝ)/(G.card*q (Y i)))
    {B : ℝ} (hp : ∀ a, ∑ n ∈ (F.filter fun i ↦ A i = a).image Y, q n ≤ B) :
    ∑ i ∈ F, (ratio i)⁻¹ ≤ J.card * B := by
  have hm : ∀ i ∈ F, A i ∈ J.image A := fun _ hi ↦ mem_image_of_mem _ (hfj hi)
  have hj : (J.card:ℝ) = ∑ a ∈ J.image A, ((J.filter fun i ↦ A i = a).card:ℝ) := by
    rw [← Nat.cast_sum,← card_eq_sum_card_fiberwise (fun i h ↦ mem_image_of_mem A h)]
  rw [← sum_fiberwise_of_maps_to hm,hj,sum_mul]
  refine sum_le_sum fun a _ ↦ ?_
  refine (empirical_inverse Y (filter_subset_filter _ hfj)
    (fun i h ↦ hq i (mem_filter.mp h).1) ?_).trans
    (mul_le_mul_of_nonneg_left (hp a) (Nat.cast_nonneg _))
  intro i hi
  have := hr i (mem_filter.mp hi).1
  rw [(mem_filter.mp hi).2] at this
  exact this

theorem reciprocal_cauchy {F : Finset ℕ} {ratio : ℕ → ℝ} (hp : ∀ i ∈ F, 0 < ratio i) :
    (F.card:ℝ)^2 ≤ (∑ i ∈ F, (ratio i)⁻¹) * ∑ i ∈ F, ratio i := by
  rcases F.eq_empty_or_nonempty with rfl|h
  · simp
  have ht := sq_sum_div_le_sum_sq_div F (fun _ ↦ (1:ℝ)) hp
  simpa [mul_comm] using (div_le_iff₀ (sum_pos hp h)).mp ht

end RokickiConstant.GapCarry
