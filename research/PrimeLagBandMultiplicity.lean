/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagBandSplit

/-! # The five ordered multiplicity patterns for four slots -/

open Finset
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Band

private theorem swap₁ (J : Finset ℕ) (f : ℕ → ℕ → ℕ → ℝ) :
    threeOffsets J f = threeOffsets J (fun x y z ↦ f y x z) := by
  unfold threeOffsets
  rw [sum_comm]
  exact sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ sum_congr rfl fun z _ ↦ by
    refine if_congr ?_ rfl rfl
    exact and_congr ne_comm and_comm

private theorem swap₂ (J : Finset ℕ) (f : ℕ → ℕ → ℕ → ℝ) :
    threeOffsets J f = threeOffsets J (fun x y z ↦ f x z y) := by
  unfold threeOffsets
  refine sum_congr rfl fun x _ ↦ ?_
  rw [sum_comm]
  exact sum_congr rfl fun y _ ↦ sum_congr rfl fun z _ ↦ by
    refine if_congr ?_ rfl rfl
    rw [show x ≠ z ↔ z ≠ x from ne_comm,show y ≠ x ↔ x ≠ y from ne_comm,
      show y ≠ z ↔ z ≠ y from ne_comm,and_left_comm]

private theorem split_triple_sum (J : Finset ℕ) (F : Tensor) :
    threeOffsets J (fun x y z ↦ ∑ v ∈ J, F x y z v) =
      fourOffsets J F + threeOffsets J (fun x y z ↦ F x y z x) +
        threeOffsets J (fun x y z ↦ F x y z y) + threeOffsets J (fun x y z ↦ F x y z z) := by
  unfold threeOffsets fourOffsets
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun x hx ↦ sum_congr rfl fun y hy ↦ sum_congr rfl fun z hz ↦ ?_
  by_cases h : x ≠ y ∧ z ≠ x ∧ z ≠ y
  · simp only [if_pos h]
    rw [split_three hx hy hz h.1 h.2.1 h.2.2]
    congr 3
    exact sum_congr rfl fun v _ ↦ by simp [separate,h.1,h.2.1.symm,h.2.2.symm]
  have he (v : ℕ) : ¬(x ≠ y ∧ z ≠ v ∧ separate x y z v) :=
    fun hh ↦ h ⟨hh.1,hh.2.2.1.symm,hh.2.2.2.2.1.symm⟩
  simp only [if_neg h,if_neg (he _),sum_const_zero,add_zero]

theorem multiplicityLaw_proof : multiplicityLaw := by
  rintro J F ⟨h₁,h₂,h₃⟩
  have hx : (fun x y z ↦ F x y z x) = fun x y z ↦ F x x y z :=
    funext fun x ↦ funext fun y ↦ funext fun z ↦ (h₃ x y z x).trans (h₂ x y x z)
  have hy : threeOffsets J (fun x y z ↦ F x y z y) =
      threeOffsets J (fun x y z ↦ F x y z x) := by
    rw [swap₁]
    exact congrArg (threeOffsets J) (funext fun x ↦ funext fun y ↦ funext fun z ↦ h₁ y x z x)
  have hz : threeOffsets J (fun x y z ↦ F x y z z) =
      threeOffsets J (fun x y z ↦ F x y z y) := by
    rw [swap₂]
    exact congrArg (threeOffsets J) (funext fun x ↦ funext fun y ↦ funext fun z ↦ h₂ x z y y)
  have ht : (fun x y ↦ F x x y x) = fun x y ↦ F x x x y :=
    funext fun x ↦ funext fun y ↦ h₃ x x y x
  have h := split_triple J (fun x y z ↦ ∑ v ∈ J, F x y z v)
    (fun x y z ↦ sum_congr rfl fun v _ ↦ h₁ x y z v)
    (fun x y z ↦ sum_congr rfl fun v _ ↦ h₂ x y z v)
  rw [total,h,split_triple_sum,hz,hy,hx,split_pair_sum J (fun x y z ↦ F x x y z),
    ht,split_pair J (fun x y ↦ F x x x y),oneOffset]
  ring

end RokickiConstant.MarkedMoments.Lag.Band
#print axioms RokickiConstant.MarkedMoments.Lag.Band.multiplicityLaw_proof
