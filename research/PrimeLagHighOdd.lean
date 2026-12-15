/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagHighOffCenterTargets
import research.PrimeLagHighWindowSplit

/-! # Reducing the signed error to anchored odd residuals -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Band.High

private theorem trim_inside {u x : ℝ} (hx : |x| ≤ u) : trim u x = x := by
  rw [trim,min_eq_right (abs_le.mp hx).2,max_eq_right (abs_le.mp hx).1]

theorem trim_neg {u : ℝ} (hu : 0 ≤ u) (x : ℝ) : trim u (-x) = -trim u x := by
  by_cases ha : x ≤ -u
  · simp only [trim,min_eq_right (show x ≤ u by linarith),max_eq_left ha,
      min_eq_left (show u ≤ -x by linarith),max_eq_right (show -u ≤ u by linarith),neg_neg]
  by_cases hb : u ≤ x
  · have hc : -x ≤ -u := by linarith
    simp only [trim,min_eq_right (show -x ≤ u by linarith),max_eq_left hc,
      min_eq_left hb,max_eq_right (show -u ≤ u by linarith)]
  have hx : |x| ≤ u := abs_le.mpr ⟨(not_le.mp ha).le,(not_le.mp hb).le⟩
  rw [trim_inside hx,trim_inside (by rwa [abs_neg] : |-x| ≤ u)]

theorem trim_increment {u x A M : ℝ} (ha : 0 ≤ A) (hm : A ≤ M) (hu : 16*M ≤ u) :
    u^4 * (((x+A) - trim u (x+A)) - (x - trim u x)) ≤ 16*M * (x+A)^4 := by
  have hp := ha.trans hm
  have hp' : 0 ≤ u := by linarith
  by_cases h : |x+A| ≤ u/2
  · have hx : |x| ≤ u := by
      obtain ⟨h₁,h₂⟩ := abs_le.mp h
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    rw [trim_inside hx,trim_inside (h.trans (show u/2 ≤ u by linarith)),sub_self,sub_self,sub_zero,mul_zero]
    positivity
  have ht : trim u x ≤ trim u (x+A) :=
    max_le_max le_rfl (min_le_min le_rfl (le_add_of_nonneg_right ha))
  have hk := pow_le_pow_left₀ hp'
    (show u ≤ 2*|x+A| by linarith only [not_le.mp h]) 4
  rw [mul_pow,show (4:ℕ) = 2*2 by decide,pow_mul |x+A|,sq_abs,← pow_mul] at hk
  refine le_trans (b := u^4 * M) (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) ?_
  norm_num at hk
  linarith only [mul_le_mul_of_nonneg_right hk hp]

theorem residual_sum (n H : ℕ) (T : ℕ → ℝ) (u : ℝ) :
    residual n H T u =
      ∑ t ∈ range H, ∑ p ∈ intervalPrimes (oddPrime n) (oddPrime (2*n)),
        turnIm p * (T (p+t) - trim u (T (p+t))) := by
  have h (x : ℕ) :
      shellLead n H x * (T x - trim u (T x)) =
        ∑ i ∈ Ico n (2*n), if x ∈ Ico (oddPrime i) (oddPrime i+H) then
          turnIm (oddPrime i) * (T x - trim u (T x)) else 0 := by
    rw [lead_eq,sum_mul,window,sum_filter]
    refine sum_congr rfl fun i _ ↦ ?_
    rcases oddPrime_mod_four i with h|h <;> simp [turnIm,raceSign,h]
  unfold residual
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

end RokickiConstant.MarkedMoments.Lag.Band.High
#print axioms RokickiConstant.MarkedMoments.Lag.Band.High.residual_sum
