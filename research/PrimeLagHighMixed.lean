/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagHighDepth
import research.PrimeLagBandMixed

/-! # Correlation of the level-r test with genuine prime anchors -/

open Finset Real
namespace RokickiConstant.MarkedMoments.Lag.Band.High

open Filter ArithmeticFunction
open scoped ArithmeticFunction.Moebius
variable {r : ℕ}

private theorem mixed_sum (r : ℕ) {n h : ℕ} (hh : h ≤ oddPrime n) :
    let P := intervalPrimes (oddPrime n) (oddPrime (2*n))
    symShift (oddPrime (2*n)) (shellPrimes n) (sample r n) h =
      ((∑ p ∈ P, sample r n (p+h)) + (∑ p ∈ P, sample r n (p-h))) / 2 := by
  intro P
  let Z := oddPrime (2*n)
  have ht (p) : shellPrimes n p = if p ∈ P then 1 else 0 := by
    simp only [P,intervalPrimes,mem_filter,mem_Ico,shellPrimes_eq,and_comm]
  have hi (i) :
      (if i+h < Z then shellPrimes n i * sample r n (i+h) +
          shellPrimes n (i+h) * sample r n i else 0) =
        (if i ∈ P then sample r n (i+h) else 0) + (if i+h ∈ P then sample r n i else 0) := by
    rw [ht,ht]
    by_cases hs : i+h < Z
    · simp [hs,ite_mul]
    have hn : i+h ∉ P := fun he ↦ hs (mem_Ico.mp (mem_filter.mp he).1).2
    have he : sample r n (i+h) = 0 := by
      rw [sample,clipped,if_neg fun hx ↦ hs (mem_Ico.mp hx).2,mul_zero]
    simp [hs,hn,he]
  have he : (range Z).filter (· ∈ P) = P :=
    filter_mem_eq_inter .. |>.trans (inter_eq_right.mpr fun _ hp ↦
      mem_range.mpr (mem_Ico.mp (mem_filter.mp hp).1).2)
  dsimp only [Z] at hi he
  rw [symShift]
  simp_rw [hi]
  rw [sum_add_distrib,← sum_filter,← sum_filter,he]
  congr 2
  refine sum_bij (fun i _ ↦ i+h) (fun i hi ↦ (mem_filter.mp hi).2)
    (fun _ _ _ _ he ↦ Nat.add_right_cancel he) ?_ (fun _ _ ↦ by simp)
  intro p hp
  obtain ⟨ha,hb⟩ := mem_Ico.mp (mem_filter.mp hp).1
  exact ⟨p-h,mem_filter.mpr ⟨mem_range.mpr ((Nat.sub_le _ _).trans_lt hb),
    by rwa [Nat.sub_add_cancel (hh.trans ha)]⟩,Nat.sub_add_cancel (hh.trans ha)⟩

theorem mixedRate (hr₀ : 2 ≤ r) (hr : rate r 1) : shiftRate r shellPrimes := by
  intro A j
  filter_upwards [hr A j,levelLaw_proof hr₀,small_scale,log_power_le A,log_top.eventually_ge_atTop 1]
    with n ha hy hs hu hl h hh
  have hw := (le_trans (by exact_mod_cast hh.trans hu : h ≤ n) (shell_start n).le)
  let P := intervalPrimes (oddPrime n) (oddPrime (2*n))
  have he (right : Bool) :
      |(∑ p ∈ P, sample r n (offset right p h)) - scale n * n * corr (level r n) h| ≤
        n / (Real.log n)^j := by
    have ht := ha h hh (fun _ ↦ h) (fun _ ↦ le_rfl) right
    simp only [Fin.prod_univ_one,((covarianceLaw_proof _ hy.1).2 h).1] at ht
    simp only [sample,← mul_sum]
    rw [mul_assoc (scale n) (n:ℝ),← mul_sub,abs_mul,abs_of_nonneg hs.1]
    refine (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans ?_
    have hp := zero_lt_one.trans_le hl
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact ht
  rw [mixed_sum r hw,abs_le]
  have h₁ := abs_le.mp (he true)
  have h₂ := abs_le.mp (he false)
  simp only [offset,if_true,Bool.false_eq_true,if_false,P] at h₁ h₂
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]

end RokickiConstant.MarkedMoments.Lag.Band.High
#print axioms RokickiConstant.MarkedMoments.Lag.Band.High.mixedRate
