/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import Mathlib.Algebra.BigOperators.Intervals
import research.PrimeWordLoopWindowTargets

/-! # A double sum with two opposite corner triangles -/

open Finset
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Words.Loops

theorem sum_shift {f : ℕ → ℤ} {p : ℕ} (hf : Function.Periodic f p) (a : ℕ) :
    ∑ i ∈ range p, f (a+i) = ∑ i ∈ range p, f i := by
  have h := (sum_range_add f a p).symm.trans
    (by rw [Nat.add_comm a p, sum_range_add f p a])
  simp only [Nat.add_comm p, hf _] at h
  omega

private theorem ramp (s P : ℕ) :
    (∑ i ∈ range P, 2*((s-i:ℕ):ℤ)) ≤ (s:ℤ)*(s+1) := by
  induction s generalizing P with
  | zero => simp
  | succ s ih =>
    cases P with
    | zero => simp; positivity
    | succ P =>
      rw [Finset.sum_range_succ']
      simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_zero,Nat.cast_succ]
      nlinarith only [ih P]

private def cell (s i j : ℕ) : ℤ := if i+j < s then 2 else 0

private theorem triangle (P Q s : ℕ) :
    (∑ i ∈ range P, ∑ j ∈ range Q, cell s i j) ≤ (s:ℤ)*(s+1) := by
  refine le_trans (sum_le_sum ?_) (ramp s P)
  intro i _
  have he (j : ℕ) : cell s i j = 2*(if i+j < s then 1 else 0) := by
    unfold cell
    split <;> simp
  simp only [he,←mul_sum,sum_boole]
  apply mul_le_mul_of_nonneg_left _ (by decide)
  apply Nat.cast_le.mpr
  exact (card_le_card (show {j ∈ range Q | i+j < s} ⊆ range (s-i) from
    fun j hj ↦ mem_range.mpr (by have := (mem_filter.mp hj).2; omega))).trans (card_range _).le

private theorem reflected (P Q s : ℕ) :
    (∑ i ∈ range P, ∑ j ∈ range Q, cell s (P-1-i) (Q-1-j)) ≤ (s:ℤ)*(s+1) := by
  simp_rw [Finset.sum_range_reflect]
  rw [Finset.sum_range_reflect (fun i ↦ ∑ j ∈ range Q, cell s i j)]
  exact triangle P Q s

/-- Shift by half the uncovered width, modulo a common period. The
two possible errors are bounded by the opposite corner triangles. -/
theorem sharpWindowLaw_proof : sharpWindowLaw := by
  intro f g P Q s hf hg hp hq h₁ h₂ he
  let F := ∑ i ∈ range P, f i
  let G := ∑ i ∈ range Q, g i
  let a := s / 2
  let b := s-a
  let M := (a+1)*P*Q
  let t := M-a
  have hP : 0 < P := Nat.pos_of_ne_zero (by rintro rfl; simp at hp)
  have hQ : 0 < Q := Nat.pos_of_ne_zero (by rintro rfl; simp at hq)
  have ht : a+t = M := Nat.add_sub_of_le ((Nat.le_succ a).trans
    ((Nat.le_mul_of_pos_right _ hP).trans (Nat.le_mul_of_pos_right _ hQ)))
  have hf' : Function.Periodic f M := by
    have hh := hf.nat_mul ((a+1)*Q)
    simpa only [M,Nat.cast_id,Nat.mul_assoc,Nat.mul_comm Q P] using hh
  have hg' : Function.Periodic g M := by simpa [M] using hg.nat_mul ((a+1)*P)
  have hsum : ∑ i ∈ range P, ∑ j ∈ range Q, (f (t+i+j) - g (t+i+j)) =
      Q*F - P*G := by
    simp only [sum_sub_distrib, sum_shift hg]
    rw [sum_comm]
    have hall (j : ℕ) : (∑ i ∈ range P, f (t+i+j)) = F := by
      simpa only [Nat.add_right_comm t j] using sum_shift hf (t+j)
    simp only [hall,sum_const,card_range,nsmul_eq_mul,G]
  have hu (i : ℕ) (hi : i ∈ range P) (j : ℕ) (hj : j ∈ range Q) :
      f (t+i+j) - g (t+i+j) ≤ cell a i j + cell b (P-1-i) (Q-1-j) := by
    rw [mem_range] at hi hj
    unfold cell
    split
    · have := h₁ (t+i+j); have := h₂ (t+i+j); split <;> omega
    split
    · have := h₁ (t+i+j); have := h₂ (t+i+j); omega
    have hh : i+j-a+s+1 < P+Q := by unfold b at *; omega
    rw [show t+i+j = i+j-a+M by omega,hf',hg',he _ hh]
    omega
  have hh := sum_le_sum fun i hi ↦ sum_le_sum (hu i hi)
  rw [hsum] at hh
  simp only [sum_add_distrib] at hh
  have hw := hh.trans (add_le_add (triangle P Q a) (reflected P Q b))
  have hl := mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ F by exact hp) (Int.natCast_nonneg Q)
  have hr := mul_le_mul_of_nonneg_left (show G ≤ (-1:ℤ) by unfold G; omega) (Int.natCast_nonneg P)
  have ha : (a:ℤ) + b = s := by unfold a b; omega
  have hd : (b:ℤ) - a = 0 ∨ (b:ℤ) - a = 1 := by unfold a b; omega
  exact_mod_cast (show (2:ℤ)*(P+Q) ≤ (s+1)^2 by
    rw [←ha]; rcases hd with hd|hd <;> nlinarith only [hw,hl,hr,hd])

theorem of_shifted {P s : ℕ} (h : 2*P ≤ (s+1)^2) : P ≤ 2*s^2 := by
  by_cases hs : s = 0
  · subst s; simp at h; omega
  nlinarith [show 1 ≤ s by omega]

theorem windowLaw_proof : windowLaw := by
  intro f g P Q s hf hg hp hq h₁ h₂ he
  exact of_shifted (sharpWindowLaw_proof f g P Q s hf hg hp hq h₁ h₂ he)

end RokickiConstant.MarkedMoments.Lag.Words.Loops

#print axioms RokickiConstant.MarkedMoments.Lag.Words.Loops.windowLaw_proof
#print axioms RokickiConstant.MarkedMoments.Lag.Words.Loops.sharpWindowLaw_proof
