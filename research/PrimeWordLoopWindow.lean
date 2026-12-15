/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeWordLoopWindowTargets

/-! # A double sum supported near the corner -/

open Finset
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Words.Loops

theorem sum_shift {f : ℕ → ℤ} {p : ℕ} (hf : Function.Periodic f p) (a : ℕ) :
    ∑ i ∈ range p, f (a+i) = ∑ i ∈ range p, f i := by
  have h := (sum_range_add f a p).symm.trans
    (by rw [Nat.add_comm a p, sum_range_add f p a])
  simp only [Nat.add_comm p, hf _] at h
  omega

private theorem last_count (p s : ℕ) :
    (∑ i ∈ range p, if p ≤ i+s then (1:ℤ) else 0) ≤ s := by
  rw [sum_boole, Nat.cast_le]
  refine (card_le_card (t := Ico (p-s) p) ?_).trans ?_
  · intro i hi
    simp only [mem_filter,mem_range,mem_Ico] at *
    omega
  · rw [Nat.card_Ico]; omega

theorem windowLaw_proof : windowLaw := by
  intro f g P Q s hf hg hp hq h₁ h₂ he
  let F := ∑ i ∈ range P, f i
  let G := ∑ i ∈ range Q, g i
  have hsum : ∑ i ∈ range P, ∑ j ∈ range Q, (f (i+j) - g (i+j)) =
      Q*F - P*G := by
    simp only [sum_sub_distrib, sum_shift hg]
    rw [sum_comm]
    have hall (j : ℕ) : (∑ i ∈ range P, f (i+j)) = F := by
      simpa only [Nat.add_comm j] using sum_shift hf j
    simp only [hall,sum_const,card_range,nsmul_eq_mul,G]
  have hu (i : ℕ) (hi : i ∈ range P) :
      (∑ j ∈ range Q, (f (i+j) - g (i+j))) ≤
        (if P ≤ i+s then (1:ℤ) else 0) * (2*s) := by
    rw [mem_range] at hi
    split
    · rw [one_mul]
      apply le_trans _ (mul_le_mul_of_nonneg_left (last_count Q s) (by decide : (0:ℤ) ≤ 2))
      rw [mul_sum]
      apply sum_le_sum
      intro j hj
      split
      · have := h₁ (i+j); have := h₂ (i+j); omega
      · rw [he _ (by omega),sub_self,mul_zero]
    · rw [zero_mul]
      apply sum_nonpos
      intro j hj
      rw [mem_range] at hj
      rw [he _ (by omega),sub_self]
  have hh := sum_le_sum hu
  rw [hsum, ← sum_mul] at hh
  have hw := hh.trans (mul_le_mul_of_nonneg_right (last_count P s) (by positivity))
  have hl := mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ F by exact hp) (Int.natCast_nonneg Q)
  have hr := mul_le_mul_of_nonneg_left (show G ≤ (-1:ℤ) by unfold G; omega) (Int.natCast_nonneg P)
  exact_mod_cast (show (P:ℤ) + Q ≤ 2*s^2 by nlinarith only [hw,hl,hr])

end RokickiConstant.MarkedMoments.Lag.Words.Loops

#print axioms RokickiConstant.MarkedMoments.Lag.Words.Loops.windowLaw_proof
