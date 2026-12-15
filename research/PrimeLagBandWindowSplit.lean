/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagBandSide
import research.PrimeLagSplit

/-! # Transfer from a uniform one-sided bound to windows containing the anchor -/

open Finset Real
namespace RokickiConstant.MarkedMoments.Lag.Band

noncomputable def scale (n : ℕ) := testScale (oddPrime n) (oddPrime (2*n))

noncomputable def scaled (n i : ℕ) :=
  scale n * clipped (depth n) (oddPrime n) (oddPrime (2*n)) i

theorem scaled_window (n H : ℕ) :
    windowTest n H (depth n) 20 = testWindow (oddPrime (2*n)) H turnIm (scaled n) := by
  unfold windowTest scaled scale clipped
  simp only [mul_ite,mul_zero]

theorem weighted_fourth_sum (n H : ℕ) (T : ℕ → ℝ) :
    weightedFourth n H T =
      ∑ t ∈ range H, ∑ p ∈ intervalPrimes (oddPrime n) (oddPrime (2*n)), T (p+t)^4 := by
  have h (x) : (window n H x).card * T x ^ 4 =
      ∑ i ∈ Ico n (2*n), if x ∈ Ico (oddPrime i) (oddPrime i + H) then T x ^ 4 else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,window]
  unfold weightedFourth
  simp_rw [h]
  rw [sum_comm]
  simp_rw [index_sum]
  rw [sum_comm (s:=range H)]
  refine sum_congr rfl fun i hi ↦ ?_
  have hp := oddPrime_strictMono (mem_Ico.mp hi).2
  rw [← sum_filter,show (range (oddPrime (2*n) + H)).filter
    (fun x ↦ x ∈ Ico (oddPrime i) (oddPrime i + H)) = Ico (oddPrime i) (oddPrime i + H) by
      ext; simp only [mem_filter,mem_Ico,mem_range]; omega]
  rw [sum_Ico_eq_sum_range,show oddPrime i + H - oddPrime i = H by omega]

theorem split_window {n H p t : ℕ} (hp : p ∈ intervalPrimes (oddPrime n) (oddPrime (2*n)))
    (hm : p % 4 = 1 ∨ p % 4 = 3) (ht : t < H) (hh : H ≤ oddPrime n) :
    windowTest n H (depth n) 20 (p+t) = scale n * turnIm p *
      (rawSide n (H-t-1) false p + test (depth n) 20 p + rawSide n t true p) := by
  let Y := oddPrime n
  let Z := oddPrime (2*n)
  let l := H-t-1
  let f (i) := turnIm i * scaled n i
  have hY : Y ≤ p := (mem_Ico.mp (mem_filter.mp hp).1).1
  have hl : l ≤ p := (Nat.sub_le ..).trans ((Nat.sub_le ..).trans (hh.trans hY))
  have hw : windowTest n H (depth n) 20 (p+t) = ∑ i ∈ Ico (p-l) (p+t+1), f i := by
    rw [scaled_window]
    change (∑ i ∈ range Z, if p+t ∈ Ico i (i+H) then f i else 0) = _
    rw [← sum_filter]
    refine sum_subset ?_ ?_
    · intro i hi
      have := mem_Ico.mp (mem_filter.mp hi).2
      exact mem_Ico.mpr (by unfold l; omega)
    · intro i hi hn
      have hu : Z ≤ i := by
        by_contra! hu
        have := mem_Ico.mp hi
        exact hn (mem_filter.mpr ⟨mem_range.mpr hu,mem_Ico.mpr (by unfold l at *; omega)⟩)
      change oddPrime (2*n) ≤ i at hu
      simp [f,scaled,clipped,not_lt_of_ge hu]
  rw [hw,lag_split_interval _ _ _ hl,mul_add,mul_add]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · rw [rawSide,mul_sum]
    refine sum_congr rfl fun a ha ↦ ?_
    unfold f scaled
    rw [turnIm_shift_minus hm ((mem_Ioc.mp ha).2.trans hl)]
    simp only [offset,Bool.false_eq_true,if_false]
    ring
  · unfold f scaled clipped
    rw [if_pos (mem_filter.mp hp).1]
    ring
  rw [rawSide,mul_sum]
  refine sum_congr rfl fun a ha ↦ ?_
  unfold f scaled
  rw [turnIm_shift_plus hm]
  simp only [offset,if_true]
  ring

end RokickiConstant.MarkedMoments.Lag.Band
