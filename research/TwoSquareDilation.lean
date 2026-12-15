/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.TwoSquareDilationStep

/-! # Linear independence of the dyadic dilates modulo bounded functions -/

open Finset
namespace RokickiConstant.TwoSquare
noncomputable section

def combination (h : ℕ) (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range (h+1), a i * B (2^i*n)

private theorem majorant (h : ℕ) (a : ℕ → ℝ) :
    ∃ L : ℝ, 0 < L ∧ ∀ n, |combination h a n| ≤ L * B (2^h*n) := by
  refine ⟨1 + ∑ i ∈ range (h+1), |a i|,by positivity,fun n ↦ ?_⟩
  unfold combination
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [add_mul,one_mul,Finset.sum_mul]
  refine le_add_of_nonneg_of_le (B_nonneg _) (sum_le_sum ?_)
  intro i hi
  rw [abs_mul,abs_of_nonneg (B_nonneg _)]
  exact mul_le_mul_of_nonneg_left (B_mono (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ (mem_range.mp hi))))) (abs_nonneg _)

/-- Division by X−2 on coefficients in ascending order. -/
private theorem quotient (h : ℕ) (a : ℕ → ℝ) :
    ∃ q : ℕ → ℝ, q (h+1) = 0 ∧ ∀ i ≤ h, q i = a (i+1) + 2*q (i+1) := by
  let q (i : ℕ) := ∑ j ∈ range (h+1-i), 2^j * a (i+1+j)
  refine ⟨q,by simp [q],?_⟩
  intro i hi
  unfold q
  rw [show h+1-i = (h+1-(i+1))+1 by omega,Finset.sum_range_succ',Finset.mul_sum]
  simp only [pow_zero,one_mul,add_zero]
  rw [add_comm]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [show i+1+(j+1) = i+1+1+j by omega,pow_succ',mul_assoc]

private theorem expand (h : ℕ) (a q : ℕ → ℝ) (hq : q (h+1) = 0)
    (hd : ∀ i ≤ h, q i = a (i+1) + 2*q (i+1)) (n : ℕ) :
    combination h q (2*n) - 2*combination h q n + (a 0 + 2*q 0)*B n =
      combination (h+1) a n := by
  have he : combination h q (2*n) =
      (∑ i ∈ range (h+1), a (i+1) * B (2^(i+1)*n)) +
      2 * ∑ i ∈ range (h+1), q (i+1) * B (2^(i+1)*n) := by
    rw [Finset.mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    rw [hd i (Nat.le_of_lt_succ (mem_range.mp hi)),pow_succ,mul_assoc (2^i : ℕ)]
    ring
  have hf : combination (h+1) q n = combination h q n := by
    simp only [combination,Finset.sum_range_succ (n := h+1),hq,zero_mul,add_zero]
  rw [he,← hf]
  unfold combination
  rw [Finset.sum_range_succ' (fun i ↦ q i * B (2^i*n)) (h+1),
    Finset.sum_range_succ' (fun i ↦ a i * B (2^i*n)) (h+1)]
  simp only [pow_zero,one_mul]
  ring

theorem dilationLaw_proof : dilationLaw := by
  intro h
  induction h with
  | zero =>
    intro a C hb i hi
    have he := eliminate (A := fun _ ↦ 0) (a := a 0) (C := |C|) (M := 1) (L := 1)
      (abs_nonneg _) zero_lt_one (fun n ↦ by simpa using B_nonneg n)
      (fun n ↦ by simpa using (hb n).trans (le_abs_self C))
    rw [Nat.le_zero.mp hi,he.1]
  | succ h ih =>
    intro a C hb
    obtain ⟨q,hq,hd⟩ := quotient h a
    obtain ⟨L,hL,hb'⟩ := majorant h q
    obtain ⟨hr,ht⟩ := eliminate (a := a 0 + 2*q 0) ((abs_nonneg _).trans (hb 1)) hL hb'
      (fun n ↦ by rw [expand h a q hq hd]; exact hb n)
    have hz := ih q C ht
    intro i hi
    cases i with
    | zero => linarith [hz 0 (by omega)]
    | succ i =>
      have hh : q (i+1) = 0 := if e : i+1 ≤ h then hz _ e else by rwa [show i+1 = h+1 by omega]
      linarith [hd i (by omega),hz i (by omega)]

end
end RokickiConstant.TwoSquare

#print axioms RokickiConstant.TwoSquare.dilationLaw_proof
