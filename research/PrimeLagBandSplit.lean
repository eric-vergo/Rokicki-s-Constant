/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagBandMomentTargets

/-! # Separating up to three equal slots -/

open Finset
namespace RokickiConstant.MarkedMoments.Lag.Band
variable {J : Finset ℕ} {x y z : ℕ}

theorem split_one (hx : x ∈ J) (f : ℕ → ℝ) :
    ∑ i ∈ J, f i = (∑ i ∈ J, if x ≠ i then f i else 0) + f x := by
  have he : f x = ∑ i ∈ J, if x = i then f i else 0 := by rw [sum_ite_eq,if_pos hx]
  rw [he,← sum_add_distrib]
  exact sum_congr rfl fun i _ ↦ by by_cases h : x = i <;> simp [h]

theorem split_two (hx : x ∈ J) (hy : y ∈ J) (h : x ≠ y) (f : ℕ → ℝ) :
    ∑ i ∈ J, f i = (∑ i ∈ J, if i ≠ x ∧ i ≠ y then f i else 0) + f x + f y := by
  rw [split_one hy,split_one hx (fun i ↦ if y ≠ i then f i else 0),if_pos h.symm]
  congr 2
  exact sum_congr rfl fun i _ ↦ by
    simp only [ite_and,show i ≠ x ↔ x ≠ i from ne_comm,show i ≠ y ↔ y ≠ i from ne_comm]

theorem split_three (hx : x ∈ J) (hy : y ∈ J) (hz : z ∈ J) (h : x ≠ y)
    (h₁ : z ≠ x) (h₂ : z ≠ y) (f : ℕ → ℝ) :
    ∑ i ∈ J, f i =
      (∑ i ∈ J, if z ≠ i ∧ x ≠ i ∧ y ≠ i then f i else 0) + f x + f y + f z := by
  rw [split_one hz,split_two hx hy h (fun i ↦ if z ≠ i then f i else 0),if_pos h₁,if_pos h₂]
  congr 3
  exact sum_congr rfl fun i _ ↦ by
    by_cases hz : z = i
    · simp [hz]
    simp only [show i ≠ x ↔ x ≠ i from ne_comm,show i ≠ y ↔ y ≠ i from ne_comm]
    simp [hz,ite_and]

theorem split_pair (J : Finset ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ x ∈ J, ∑ y ∈ J, f x y = twoOffsets J f + ∑ x ∈ J, f x x := by
  rw [twoOffsets,← sum_add_distrib]
  exact sum_congr rfl fun x hx ↦ split_one hx (f x)

theorem split_pair_sum (J : Finset ℕ) (f : ℕ → ℕ → ℕ → ℝ) :
    twoOffsets J (fun x y ↦ ∑ z ∈ J, f x y z) =
      threeOffsets J f + twoOffsets J (fun x y ↦ f x y x) + twoOffsets J (fun x y ↦ f x y y) := by
  unfold twoOffsets threeOffsets
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun x hx ↦ sum_congr rfl fun y hy ↦ ?_
  by_cases h : x ≠ y
  · simp only [if_pos h,and_iff_right h]
    exact split_two hx hy h (f x y)
  simp [h]

theorem split_triple (J : Finset ℕ) (f : ℕ → ℕ → ℕ → ℝ)
    (h₁ : ∀ x y z, f x y z = f y x z) (h₂ : ∀ x y z, f x y z = f x z y) :
    ∑ x ∈ J, ∑ y ∈ J, ∑ z ∈ J, f x y z =
      threeOffsets J f + 3 * twoOffsets J (fun x y ↦ f x x y) + ∑ x ∈ J, f x x x := by
  have h₃ : twoOffsets J (fun x y ↦ f x y x) = twoOffsets J (fun x y ↦ f x x y) := by
    unfold twoOffsets
    exact sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ by dsimp only; rw [h₂ x y x]
  have h₄ : twoOffsets J (fun x y ↦ f x y y) = twoOffsets J (fun x y ↦ f x x y) := by
    unfold twoOffsets
    rw [sum_comm]
    exact sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ by
      dsimp only
      rw [h₁ y x x,h₂ x y x]
      exact if_congr ne_comm rfl rfl
  rw [split_pair J (fun x y ↦ ∑ z ∈ J, f x y z),split_pair_sum,h₃,h₄,
    split_pair J (fun x y ↦ f x x y)]
  ring

end RokickiConstant.MarkedMoments.Lag.Band
