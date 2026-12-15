/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeClassVarianceProgression

/-! # An exact bound for the diagonal contribution -/

open Finset
namespace RokickiConstant.PrimeClass

variable {ℓ H d q : ℕ} {w : ℕ → ℝ}

/-- A window shorter than the modulus contains at most one hit. -/
private theorem marked_sq (hH : H < ℓ) (h : ∀ i, |w i| ≤ 1) (x : ℕ) :
    (∑ i ∈ range H, if ℓ ∣ x+i then w (x+i) else 0)^2 ≤
       ∑ i ∈ range H, if ℓ ∣ x+i then (1:ℝ) else 0 := by
  by_cases hx : ∃ i ∈ range H, ℓ ∣ x+i
  · obtain ⟨i,hi,he⟩ := hx
    have hne (j : ℕ) (hj : j ∈ range H) (hne : j ≠ i) : ¬ℓ ∣ x+j := by
      intro hj'
      have hm : x+j ≡ x+i [MOD ℓ] :=
        (Nat.modEq_zero_iff_dvd.mpr hj').trans (Nat.modEq_zero_iff_dvd.mpr he).symm
      exact hne ((hm.add_left_cancel' x).eq_of_lt_of_lt
        ((mem_range.mp hj).trans hH) ((mem_range.mp hi).trans hH))
    rw [sum_eq_single_of_mem i hi (fun j hj hn ↦ if_neg (hne j hj hn)),
      sum_eq_single_of_mem i hi (fun j hj hn ↦ if_neg (hne j hj hn)), if_pos he, if_pos he]
    exact (sq_le_one_iff_abs_le_one _).mpr (h _)
  · push Not at hx
    rw [sum_eq_zero (fun i hi ↦ if_neg (hx i hi)),sum_eq_zero (fun i hi ↦ if_neg (hx i hi))]
    norm_num

private noncomputable def center (w : ℕ → ℝ) (ℓ H x : ℕ) :=
  ∑ i ∈ range H, w (x+i) * (1/(ℓ:ℝ))

private theorem sq_le_marked (hH : H < ℓ) (h : ∀ i, |w i| ≤ 1) (x : ℕ) :
    singleTest w ℓ H x ^ 2 ≤ (∑ i ∈ range H, if ℓ ∣ x+i then (1:ℝ) else 0) +
      2 * center w ℓ H x * singleTest w ℓ H x := by
  have he : center w ℓ H x - singleTest w ℓ H x =
      ∑ i ∈ range H, if ℓ ∣ x+i then w (x+i) else 0 := by
    simp only [center,singleTest,atom,← sum_sub_distrib,mul_sub,sub_sub_cancel,mul_ite,
      mul_one,mul_zero]
  have hm := marked_sq hH h x
  rw [← he] at hm
  nlinarith only [hm,sq_nonneg (center w ℓ H x)]

/-- The test has squared sum at most H over a complete coprime progression
whose step preserves the weights. -/
theorem singleTest_second (hH : H < ℓ) (hc : ℓ.Coprime d)
    (hw : Function.Periodic w q) (hd : q ∣ d) (h : ∀ i, |w i| ≤ 1) (x : ℕ) :
    ∑ k ∈ range ℓ, singleTest w ℓ H (x+d*k) ^ 2 ≤ H := by
  have hℓ := Nat.zero_lt_of_lt hH
  have he (k : ℕ) : center w ℓ H (x+d*k) = center w ℓ H x := by
    apply sum_congr rfl
    intro i _
    rw [show x+d*k+i = x+i+d*k by omega, period_multiple hw hd]
  refine le_trans (sum_le_sum (s := range ℓ)
    (fun k _ ↦ sq_le_marked hH h (x+d*k))) ?_
  simp only [sum_add_distrib, he, ← mul_sum, singleTest_mean hℓ hc hw hd H x, mul_zero,
    add_zero]
  rw [sum_comm]
  simp only [one_hit hℓ hc x, sum_const, card_range, nsmul_eq_mul, mul_one, le_refl]

end RokickiConstant.PrimeClass

#print axioms RokickiConstant.PrimeClass.singleTest_second
