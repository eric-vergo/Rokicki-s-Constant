/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.TwoSquareBinCounts

/-! # Every nonconstant digit on finitely truncated orders of two -/

open Finset Function
namespace RokickiConstant.TwoSquare

private theorem expand (h : ℕ) (g : ℕ → ℝ) :
    ∃ a : ℕ → ℝ, (∀ n, total h g (2^h*n) = combination h a n) ∧
      ((∀ i ≤ h, a i = 0) → ∀ i ≤ h, g i = 0) := by
  induction h generalizing g with
  | zero =>
    refine ⟨g,fun n ↦ ?_,id⟩
    simp [total,combination,B,card_support,mul_comm]
  | succ h ih =>
    obtain ⟨a,ha,he⟩ := ih (fun i ↦ g (i+1) - g 0)
    let b (i : ℕ) := if i = h+1 then g 0 else a i
    refine ⟨b,fun n ↦ ?_,?_⟩
    · rw [show 2^(h+1)*n = 2*(2^h*n) by ring,total_step,ha]
      unfold combination
      rw [Finset.sum_range_succ (n := h+1),show b (h+1) = g 0 by simp [b]]
      congr 1
      · apply sum_congr rfl
        intro i hi
        rw [show b i = a i from ite_eq_right (mem_range.mp hi).ne]
      · rw [pow_succ',mul_assoc]
    · intro hb i hi
      have hz : g 0 = 0 := by simpa [b] using hb (h+1) le_rfl
      cases i with
      | zero => exact hz
      | succ i =>
        have hm (j : ℕ) (hj : j ≤ h) : a j = 0 := by
          simpa [b,show j ≠ h+1 by omega] using hb j (by omega)
        simpa [hz] using he hm i (by omega)

/-- Bounded discrepancy forces the reading to be constant on the entire range. -/
theorem constant_of_bounded (h : ℕ) (g : ℕ → ℝ) (c C : ℝ)
    (hb : ∀ K : ℕ, |(∑ k ∈ range K, g (bin h k)) - c*K| ≤ C) :
    ∀ i ≤ h, g i = c := by
  obtain ⟨a,ha,he⟩ := expand h (fun i ↦ g i - c)
  have ht : ∀ n, |combination h a n| ≤ C := by
    intro n
    rw [← ha,total_prefix,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,mul_comm _ c]
    exact hb _
  exact fun i hi ↦ sub_eq_zero.mp (he (dilationLaw_proof h a C ht) i hi)

theorem binDigitLaw_proof : binDigitLaw := by
  intro b h g hb hd hn
  refine irrational_tsum_div_pow (d := fun k ↦ g (bin h k)) hb
    (fun k ↦ hd _ (min_le_left _ _)) ?_
  intro P hP hper
  have hper' : EventuallyPeriodic (fun k ↦ (g (bin h k) : ℤ)) P :=
    hper.mono fun k hk ↦ by simp only [hk]
  obtain ⟨c,C,hc⟩ := hper'.exists_abs_sum_sub_mul_le hP
  have ht := constant_of_bounded h (fun i ↦ g i) c C (fun n ↦ by
    simpa only [Int.cast_natCast] using hc n)
  obtain ⟨i,hi,j,hj,hne⟩ := hn
  apply hne
  exact_mod_cast (ht i hi).trans (ht j hj).symm

private theorem middle_bin (k : ℕ) : bin 2 k = 1 ↔ Nat.sumTwoSq k % 4 = 2 := by
  have hp : 0 < Nat.sumTwoSq k :=
    (Nat.nth_mem_of_infinite Nat.infinite_setOf_isSumTwoSq k).1
  unfold bin
  generalize Nat.sumTwoSq k = s at *
  by_cases h : 2 ∣ s
  · obtain ⟨t,rfl⟩ := h
    rw [valuation_step (by omega : 0 < t)]
    by_cases ht : 2 ∣ t
    · obtain ⟨a,rfl⟩ := ht
      rw [valuation_step (by omega : 0 < a)]
      omega
    · rw [valuation_odd ht]
      omega
  · rw [valuation_odd h]
    omega

theorem twoModFourLaw_proof : twoModFourLaw := by
  intro b hb
  have h := binDigitLaw_proof b 2 (fun i ↦ if i = 1 then 1 else 0) hb
    (fun i _ ↦ by split <;> omega) ⟨0,by decide,1,by decide,by decide⟩
  simpa only [middle_bin,Nat.cast_ite,Nat.cast_one,Nat.cast_zero] using h

end RokickiConstant.TwoSquare

#print axioms RokickiConstant.TwoSquare.constant_of_bounded
#print axioms RokickiConstant.TwoSquare.binDigitLaw_proof
#print axioms RokickiConstant.TwoSquare.twoModFourLaw_proof
