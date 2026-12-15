/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeClassVarianceProgression

/-! # From complete progression sums to finite intervals -/

open Finset
namespace RokickiConstant.PrimeClass

private theorem abs_block_sum (f : ℕ → ℝ) {B : ℝ} (hf : ∀ x, |f x| ≤ B) (a n : ℕ) :
    |∑ x ∈ range n, f (a+x)| ≤ n * B := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa only [card_range,nsmul_eq_mul] using
    sum_le_card_nsmul (range n) (fun i ↦ |f (a+i)|) B (fun i _ ↦ hf _)

private theorem shift_upper (f : ℕ → ℝ) {B : ℝ} (hf : ∀ x, |f x| ≤ B) (Z a : ℕ) :
    ∑ x ∈ range Z, f x ≤ ∑ x ∈ range Z, f (x+a) + 2*a*B := by
  have he := (sum_range_add f Z a).symm.trans
    (by rw [Nat.add_comm Z a, sum_range_add f a Z])
  have hl := (abs_le.mp (abs_block_sum f hf Z a)).1
  have hu := (abs_le.mp (abs_block_sum f hf 0 a)).2
  simp only [Nat.zero_add] at hu
  simp only [Nat.add_comm a] at he
  linarith only [he,hl,hu]

/-- Average translated windows over all starts in a progression.
The cost of each incomplete boundary is at most its length times B. -/
theorem progression_upper (f : ℕ → ℝ) {ℓ d : ℕ} {B T : ℝ} (hℓ : 0 < ℓ)
    (hf : ∀ x, |f x| ≤ B) (ht : ∀ x, ∑ k ∈ range ℓ, f (x+d*k) ≤ T) (Z : ℕ) :
    ∑ x ∈ range Z, f x ≤ Z*T/ℓ + 2*d*ℓ*B := by
  have hb := (abs_nonneg _).trans (hf 0)
  have hu (k : ℕ) (hk : k ∈ range ℓ) :
      ∑ x ∈ range Z, f x ≤ ∑ x ∈ range Z, f (x+d*k) + 2*d*ℓ*B := by
    refine (shift_upper f hf Z (d*k)).trans (add_le_add le_rfl ?_)
    rw [Nat.cast_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (mem_range.mp hk).le) (by positivity)) hb
  have h := sum_le_sum hu
  rw [sum_const,card_range,nsmul_eq_mul,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,
    sum_comm] at h
  have he := sum_le_card_nsmul (range Z) _ T (fun x _ ↦ ht x)
  rw [card_range,nsmul_eq_mul] at he
  have hh := h.trans (add_le_add he le_rfl)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < ℓ by positivity)
  rw [mul_add,mul_div_cancel₀ _ (by positivity : (ℓ:ℝ) ≠ 0)]
  exact hh

end RokickiConstant.PrimeClass

#print axioms RokickiConstant.PrimeClass.progression_upper
