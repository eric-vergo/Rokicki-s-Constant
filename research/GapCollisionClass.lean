/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapCollisionTent

/-! # Completing the square on each fixed-parity class -/

open Finset Real
namespace RokickiConstant.GapCarry

private theorem square_comparison {x m : ℝ} (hx : 0 < x) (hm : 0 < m) (a w : ℝ) :
    8*(a*w) ≤ (9*x^2/m)*a^2 + (16*m/(9*x^2))*w^2 := by
  apply le_of_mul_le_mul_left _ (show 0 < 9*x^2*m by positivity)
  field_simp
  nlinarith only [sq_nonneg (9*x^2*a-4*m*w)]

theorem collision_class_bound (I : Finset ℕ) (Y : ℕ → ℕ)
    (hp : ∀ i ∈ I, ∀ j ∈ I, Y i % 2 = Y j % 2) (z : ℕ) {x : ℝ} (hx : 0 < x) :
    8*(∑ i ∈ I, shiftedTent x z (Y i / 2)) ≤
      9*x^2*classCollision I Y + (16+8*x)*I.card := by
  rcases I.eq_empty_or_nonempty with rfl | hi
  · simp [classCollision]
  let S := I.image Y
  let n (j : ℕ) := ((I.filter fun i ↦ Y i = j).card:ℝ)
  let w (j : ℕ) := shiftedTent x z (j/2)
  have hm : 0 < (I.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hi)
  have hu : Set.InjOn (fun j ↦ j/2) S := by
    intro a ha b hb he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    change Y i/2=Y j/2 at he
    have := hp i hi j hj
    omega
  have hw : ∑ j ∈ S, w j^2 ≤ 9*x^2+9*x^3/2 := by
    have ht := shiftedTent_squares (S.image fun j ↦ j/2) z hx
    rw [sum_image hu] at ht
    exact ht
  have he : ∑ i ∈ I, shiftedTent x z (Y i/2) = ∑ j ∈ S, n j*w j := by
    rw [← sum_fiberwise_of_maps_to (g := Y) (t := S) (fun _ hi ↦ mem_image_of_mem _ hi)]
    refine sum_congr rfl fun j _ ↦ ?_
    have he (i) (hi : i ∈ I.filter fun i ↦ Y i = j) : shiftedTent x z (Y i/2) = w j := by
      rw [(mem_filter.mp hi).2]
    rw [sum_congr rfl he,sum_const,nsmul_eq_mul]
  rw [he,mul_sum]
  refine (sum_le_sum (fun j _ ↦ square_comparison hx hm (n j) (w j))).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  refine add_le_add (le_of_eq ?_) ((mul_le_mul_of_nonneg_left hw (by positivity)).trans_eq ?_)
  · rw [div_mul_eq_mul_div,mul_div_assoc]
    rfl
  · field_simp
    ring

end RokickiConstant.GapCarry
