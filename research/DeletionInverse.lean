/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.DeletionExactTargets

/-! # Approximations to the original reading obtained by undoing finitely many deletions -/

open Real
namespace RokickiConstant.SparseDeletion

theorem mask_error (a : ℕ → Prop) (k : ℕ) :
    |maskDiff a - maskTrunc k a| ≤ 1 / 2^pairSlot (k+1) := by
  rw [maskDiff, selector_difference, maskTrunc, trunc_gap pairSlot_rapid (switched_bit a)
    (fun m hm ↦ by simp [switched, hm]), sub_sub_cancel]
  have ht := binaryTail_mem_Icc (switched_bit a) (pairSlot (k+1))
  rw [abs_of_nonneg (div_nonneg ht.1 (by positivity))]
  exact div_le_div_of_nonneg_right ht.2 (by positivity)

theorem inverse_approximation (a : ℕ → Prop) (k : ℕ) :
    ∃ u : ℤ, let t := 2 ^ scaleIndex k
             let s := 2 ^ (scaleIndex k + (k+1))
             let x := ((t : ℝ) * primeReading (selector a) - u) / (s : ℝ)
             |x - rokickiConstant| ≤ 4 / 2^scaleIndex (k+1) ∧ |x| ≤ 3 ∧ |(u : ℝ)| ≤ 4*s := by
  obtain ⟨m, hm⟩ := finite_grid k
  obtain ⟨n, hn⟩ := mask_grid.1 k a
  refine ⟨m+n, ?_⟩
  let t := (2 : ℝ)^scaleIndex k
  let s := (2 : ℝ)^(scaleIndex k + (k+1))
  let β := primeReading (selector a)
  let x := (t*β - ((m+n : ℤ) : ℝ)) / s
  have ht : 0 < t := by unfold t; positivity
  have hs : 0 < s := by unfold s; positivity
  have hs' : s = t * 2^(k+1) := pow_add _ _ _
  have he : x - rokickiConstant = ((primeReading baseline - finiteValue k) +
      (maskDiff a - maskTrunc k a)) / 2^(k+1) := by
    unfold x β
    change t * _ = (m : ℝ) at hm
    change t * _ = (n : ℝ) at hn
    rw [Int.cast_add, ← hm, ← hn, hs', maskDiff]
    field_simp
    ring
  have hb : |x - rokickiConstant| ≤ 2 / 2^pairSlot (k+1) := by
    rw [he, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2^(k+1))]
    refine (div_le_self (abs_nonneg _) (one_le_pow₀ (by norm_num))).trans ?_
    refine (abs_add_le _ _).trans ?_
    rw [abs_sub_comm]
    exact (add_le_add (finite_error k) (mask_error a k)).trans_eq (by ring)
  have hx : |x| ≤ 3 := by
    have hh := div_le_self (by norm_num : (0 : ℝ) ≤ 2)
      (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := pairSlot (k+1)))
    rw [abs_le] at hb ⊢
    constructor <;> linarith [rokickiConstant_mem_Icc.1, rokickiConstant_mem_Icc.2]
  change |x - rokickiConstant| ≤ 4 / 2^scaleIndex (k+1) ∧ |x| ≤ 3 ∧ |((m+n : ℤ) : ℝ)| ≤ 4*s
  refine ⟨hb.trans_eq ?_, hx, ?_⟩
  · rw [scaleIndex, pow_succ]
    ring
  have hv : ((m+n : ℤ) : ℝ) = t*β - x*s := by unfold x; field_simp; ring
  have ht' : t ≤ s := hs' ▸ le_mul_of_one_le_right ht.le (one_le_pow₀ (by norm_num))
  have hβ : β ∈ Set.Icc (0 : ℝ) 1 := binaryTail_mem_Icc
    (d := rokickiDigit ∘ selector a) (fun _ ↦ rokickiDigit_le_one _) 0
  rw [hv]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos ht, abs_of_pos hs, abs_of_nonneg hβ.1]
  nlinarith [hβ.2]

end RokickiConstant.SparseDeletion
