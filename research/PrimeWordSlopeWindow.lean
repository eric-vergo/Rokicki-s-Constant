/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeWordLoopWindow
import research.PrimeWordSlopeTargets

/-! # The determinant of two integer-valued periods with a common prefix -/

open Finset
namespace RokickiConstant.MarkedMoments.Lag.Words.Loops

private def corner (s i j : ℕ) : ℤ := if i+j < s then 1 else 0

private theorem area (P Q s : ℕ) :
    2*(∑ i ∈ range P, ∑ j ∈ range Q, corner s i j) ≤ (s:ℤ)*(s+1) := by
  induction P generalizing s with
  | zero => simp
  | succ P ih =>
    cases s with
    | zero => simp [corner]
    | succ s =>
      rw [sum_range_succ']
      have h : (∑ j ∈ range Q, corner (s+1) 0 j) ≤ (s:ℤ)+1 := by
        simp only [corner,zero_add,sum_boole,← Nat.cast_succ]
        exact Nat.cast_le.mpr ((card_le_card (show {j ∈ range Q | j < s+1} ⊆ range (s+1)
          from fun j hj ↦ mem_range.mpr (mem_filter.mp hj).2)).trans (card_range _).le)
      have e (i j : ℕ) : corner (s+1) (i+1) j = corner s i j := by
        simp [corner,Nat.succ_add]
      simp only [e,Nat.cast_succ]
      nlinarith only [h,ih s]

theorem periodDeterminantLaw_proof : periodDeterminantLaw := by
  intro f g P Q s m hP hQ hf hg hdiff he a b
  let M := (a+1)*P*Q
  let t := M-a
  have ht : a+t = M := Nat.add_sub_of_le ((Nat.le_succ a).trans
    ((Nat.le_mul_of_pos_right _ hP).trans (Nat.le_mul_of_pos_right _ hQ)))
  have hf' : Function.Periodic f M := by
    simpa only [M,Nat.cast_id,Nat.mul_assoc,Nat.mul_comm Q P] using hf.nat_mul ((a+1)*Q)
  have hg' : Function.Periodic g M := by simpa [M] using hg.nat_mul ((a+1)*P)
  have hsum : ∑ i ∈ range P, ∑ j ∈ range Q, (f (t+i+j) - g (t+i+j)) =
      Q*(∑ i ∈ range P, f i) - P*(∑ i ∈ range Q, g i) := by
    simp only [sum_sub_distrib,sum_shift hg]
    rw [sum_comm]
    have hall (j : ℕ) : (∑ i ∈ range P, f (t+i+j)) = ∑ i ∈ range P, f i := by
      simp_rw [Nat.add_right_comm t _ j]
      exact sum_shift hf _
    simp only [hall,sum_const,card_range,nsmul_eq_mul]
  have hu (i : ℕ) (hi : i ∈ range P) (j : ℕ) (hj : j ∈ range Q) :
      f (t+i+j) - g (t+i+j) ≤
        (m:ℤ) * (corner a i j + corner b (P-1-i) (Q-1-j)) := by
    rw [mem_range] at hi hj
    unfold corner
    have := hdiff (t+i+j)
    split <;> split <;> try (simp; omega)
    have hh : i+j-a+s+1 < P+Q := by unfold b at *; omega
    rw [show t+i+j = i+j-a+M by omega,hf',hg',he _ hh]
    simp
  have hh := sum_le_sum fun i hi ↦ sum_le_sum (hu i hi)
  rw [hsum] at hh
  simp only [← mul_sum,sum_add_distrib] at hh
  have hb := area P Q b
  have href : (∑ i ∈ range P, ∑ j ∈ range Q, corner b (P-1-i) (Q-1-j)) =
      ∑ i ∈ range P, ∑ j ∈ range Q, corner b i j := by
    simp_rw [sum_range_reflect]
    exact sum_range_reflect (fun i ↦ ∑ j ∈ range Q, corner b i j) _
  rw [href] at hh
  refine le_trans (mul_le_mul_of_nonneg_left hh (by decide : (0:ℤ) ≤ 2)) ?_
  rw [mul_left_comm,mul_add (2:ℤ)]
  exact mul_le_mul_of_nonneg_left (add_le_add (area P Q a) hb) (by positivity)

end RokickiConstant.MarkedMoments.Lag.Words.Loops

#print axioms RokickiConstant.MarkedMoments.Lag.Words.Loops.periodDeterminantLaw_proof
