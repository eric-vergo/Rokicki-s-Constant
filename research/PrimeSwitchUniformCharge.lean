/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeSwitchUniformTargets

/-! # Each disagreement can spoil at most three periods of starts -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Switch.Affine
open Template Stammer

private noncomputable def digitMark (y : ℝ) (a i : ℕ) : ℕ :=
  if fractionalBit y i = a then 1 else 0

private noncomputable def weightMarker (y : ℝ) (a h i : ℕ) :=
  ∑ j ∈ range h, (digitMark y a (i+j) : ℤ)

noncomputable def disagreements (y : ℝ) (n h : ℕ) :=
  {j ∈ Ico n (n+n-h) | fractionalBit y j ≠ fractionalBit y (j+h)}

private theorem account (y : ℝ) (a h i : ℕ) (ha : a ≤ 1) :
    (if fractionalBit y i ≠ fractionalBit y (i+h) then (1:ℤ) else 0) =
      2*(if fractionalBit y i = a ∧ fractionalBit y (i+h) = 1-(a:ℤ) then 1 else 0) +
        (weightMarker y a h (i+1) - weightMarker y a h i) := by
  have ht (j : ℕ) : digitMark y a (i+1+j) = digitMark y a (i+(j+1)) := by congr 1; omega
  unfold weightMarker
  rw [← sum_sub_distrib]
  simp_rw [ht]
  rw [sum_range_sub (fun j ↦ (digitMark y a (i+j):ℤ)),add_zero]
  unfold digitMark fractionalBit
  split_ifs <;> omega

theorem disagreements_le (y : ℝ) (a n h : ℕ) (ha : a ≤ 1) :
    (disagreements y n h).card ≤ 2*count y n n h a + h := by
  by_cases hn : n < h
  · have ho : disagreements y n h = ∅ := by
      unfold disagreements
      rw [Ico_eq_empty_of_le (by omega),filter_empty]
    simp [ho]
  have h₁ : weightMarker y a h (n+n-h) ≤ h := by
    simpa [weightMarker] using sum_le_card_nsmul (range h) (fun j ↦ (digitMark y a (n+n-h+j):ℤ)) 1
      (fun j _ ↦ by unfold digitMark; split <;> norm_num)
  have h₂ : 0 ≤ weightMarker y a h n := sum_nonneg fun _ _ ↦ Int.natCast_nonneg _
  have h₃ := sum_congr (s₁ := Ico n (n+n-h)) rfl fun i _ ↦ account y a h i ha
  rw [sum_boole,sum_add_distrib,← mul_sum,sum_boole,
    sum_Ico_sub (weightMarker y a h) (by omega : n ≤ n+n-h)] at h₃
  unfold disagreements count
  omega


noncomputable def exceptional (y : ℝ) (n P h : ℕ) :=
  Ico (2*n-(3*P+h)) (2*n) ∪ (disagreements y n h).biUnion (fun j ↦ Ico (j+1-3*P) (j+1))

theorem exceptional_card (y : ℝ) (n P h : ℕ) (hh : h ≤ P) (a : ℕ) (ha : a ≤ 1) :
    (exceptional y n P h).card ≤ 4*P+(2*count y n n h a + P)*(3*P) := by
  have hn := (disagreements_le y a n h ha).trans (Nat.add_le_add_left hh _)
  unfold exceptional
  refine (card_union_le ..).trans (Nat.add_le_add ?_ ?_)
  · rw [Nat.card_Ico]
    omega
  refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ (3*P) ?_).trans ?_)
  · intro i _
    rw [Nat.card_Ico]
    omega
  exact Nat.mul_le_mul_right _ hn

theorem clean {n P h i : ℕ} {y : ℝ}
    (hi : i ∈ Ico n (2*n)) (hx : i ∉ exceptional y n P h) :
    ∀ j ∈ Ico i (i+3*P), fractionalBit y j = fractionalBit y (j+h) := by
  intro j hj
  rw [mem_Ico] at hi hj
  have hr : i < 2*n-(3*P+h) := by
    by_contra! h
    exact hx (mem_union.mpr (.inl (mem_Ico.mpr ⟨h,hi.2⟩)))
  by_contra he
  exact hx (mem_union.mpr (.inr (mem_biUnion.mpr
    ⟨j,mem_filter.mpr ⟨mem_Ico.mpr (by omega),he⟩,mem_Ico.mpr (by omega)⟩)))

end RokickiConstant.MarkedMoments.Lag.Switch.Affine
#print axioms RokickiConstant.MarkedMoments.Lag.Switch.Affine.exceptional_card
#print axioms RokickiConstant.MarkedMoments.Lag.Switch.Affine.clean
