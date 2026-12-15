/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeSwitchAffineBuffer

/-! # Two directed counts and the number of comparisons charged per mismatch -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Switch.Affine
open Template

private noncomputable def indicator (y : ℝ) (a i : ℕ) : ℕ :=
  if fractionalBit y i = a then 1 else 0

private noncomputable def marker (y : ℝ) (a h i : ℕ) :=
  ∑ j ∈ range h, (indicator y a (i+j) : ℤ)

private noncomputable def mismatches (y : ℝ) (n h : ℕ) :=
  {j ∈ Ico n (n+n-h) | fractionalBit y j ≠ fractionalBit y (j+h)}

private theorem account (y : ℝ) (a h i : ℕ) (ha : a ≤ 1) :
    (if fractionalBit y i ≠ fractionalBit y (i+h) then (1:ℤ) else 0) =
      2*(if fractionalBit y i = a ∧ fractionalBit y (i+h) = 1-(a:ℤ) then 1 else 0) +
        (marker y a h (i+1) - marker y a h i) := by
  have ht (j : ℕ) : indicator y a (i+1+j) = indicator y a (i+(j+1)) := by congr 1; omega
  unfold marker
  rw [← sum_sub_distrib]
  simp_rw [ht]
  rw [sum_range_sub (fun j ↦ (indicator y a (i+j):ℤ)),add_zero]
  unfold indicator fractionalBit
  split_ifs <;> omega

private theorem orient (y : ℝ) (a n h : ℕ) (ha : a ≤ 1) :
    (mismatches y n h).card ≤ 2*count y n n h a + h := by
  by_cases hn : n < h
  · have ho : mismatches y n h = ∅ := by
      unfold mismatches
      rw [Ico_eq_empty_of_le (by omega),filter_empty]
    simp [ho]
  have h₁ : marker y a h (n+n-h) ≤ h := by
    simpa [marker] using sum_le_card_nsmul (range h) (fun j ↦ (indicator y a (n+n-h+j):ℤ)) 1
      (fun j _ ↦ by unfold indicator; split <;> norm_num)
  have h₂ : 0 ≤ marker y a h n := sum_nonneg fun _ _ ↦ Int.natCast_nonneg _
  have h₃ := sum_congr (s₁ := Ico n (n+n-h)) rfl fun i _ ↦ account y a h i ha
  rw [sum_boole,sum_add_distrib,← mul_sum,sum_boole,
    sum_Ico_sub (marker y a h) (by omega : n ≤ n+n-h)] at h₃
  unfold mismatches count
  omega

theorem chargeLaw_of_buffer (hf : bufferLaw) : chargeLaw := by
  intro y M u s t P h n L hrel ht hp a ha
  let A := Ico n (n+s)
  let B := Ico (n+n-(L+h)) (n+n)
  let S := mismatches y n h
  let T (j : ℕ) := Ico (j+s+1-L) (j+s+1)
  have hs : {i ∈ Ico n (n+n-P) | rokickiDigit i = 0 ∧ rokickiDigit (i+P) = 1-0} ⊆
      (A ∪ B) ∪ S.biUnion T := by
    intro r hr
    obtain ⟨hr,h₁,h₂⟩ := mem_filter.mp hr
    rw [mem_Ico] at hr
    by_contra he
    rw [mem_union,mem_union] at he
    have h₃ : n+s ≤ r := by
      by_contra! h
      exact he (.inl (.inl (mem_Ico.mpr ⟨hr.1,h⟩)))
    have h₄ : r < n+n-(L+h) := by
      by_contra! h
      exact he (.inl (.inr (mem_Ico.mpr ⟨h,by omega⟩)))
    have hx := hf y M u s t P h (r-s) L hrel (by omega) hp (by
      intro j hj
      rw [mem_Ico] at hj
      by_contra hneq
      exact he (.inr (mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨mem_Ico.mpr (by omega),hneq⟩,
        mem_Ico.mpr (by omega)⟩)))
    rw [Nat.sub_add_cancel (by omega : s ≤ r)] at hx
    omega
  have h₁ : (A ∪ B).card ≤ s+L+h := by
    refine (card_union_le ..).trans ?_
    simp only [A,B,Nat.card_Ico]
    omega
  have h₂ : (S.biUnion T).card ≤ L*(2*count y n n h a + h) := by
    rw [mul_comm]
    refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ L ?_).trans ?_)
    · intro i _
      simp only [T,Nat.card_Ico]
      omega
    exact Nat.mul_le_mul_right _ (orient y a n h ha)
  exact (card_le_card hs).trans ((card_union_le ..).trans (Nat.add_le_add h₁ h₂))

end RokickiConstant.MarkedMoments.Lag.Switch.Affine
#print axioms RokickiConstant.MarkedMoments.Lag.Switch.Affine.chargeLaw_of_buffer
