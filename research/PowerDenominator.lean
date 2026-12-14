/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PowerOrder
import research.PowerPeriod
import research.PowerExcursion

/-! # Power lower bounds for all reduced quadratic approximations -/

open Filter Real
namespace RokickiConstant.Stammer
open MarkedMoments

theorem powerDenominator_of_order (h : powerOrderLaw) : powerDenominatorLaw := by
  obtain ⟨C,hC,he⟩ := h
  refine ⟨C,hC,?_⟩
  filter_upwards [he, eventually_gt_atTop 0] with D hd hD a ha ht
  obtain ⟨hq,hper⟩ := hd a ha ht
  have hodd := (Nat.coprime_ordCompl Nat.prime_two hD.ne').symm
  obtain ⟨hp,hm⟩ := rootGrid_order_period (lt_trans Nat.zero_lt_one hq) hodd
  exact (hper _ hp hm).trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (rootGrid_order_le (lt_trans Nat.zero_lt_one hq) hodd)) (by positivity))

theorem powerConvergent_of_denominator (h : powerDenominatorLaw) : powerConvergentLaw := by
  obtain ⟨C,hC,he⟩ := h
  refine ⟨C,hC,?_⟩
  filter_upwards [he] with D hd i hi
  subst D
  apply hd _ (rokickiConstant.convergent i).reduced.symm
  rw [← Rat.cast_def]
  exact strict_convergent_error irrational_rokickiConstant' i

theorem powerOrder_of_kernel (hk : primeKernelLowerLaw)
    (hd : Tendsto (fun x : ℕ ↦ 2 * (x.primeCounting : ℝ) - (2*x).primeCounting)
      atTop atTop) :
    powerDigitLaw ∧ powerOrderLaw ∧ powerDenominatorLaw ∧ powerConvergentLaw := by
  have h₁ := powerDigit_of_excursion (powerContainment_of_deficit hd) (powerExcursion_of_kernel hk)
  have h₂ := powerOrder_of_digit h₁
  have h₃ := powerDenominator_of_order h₂
  exact ⟨h₁,h₂,h₃,powerConvergent_of_denominator h₃⟩

end RokickiConstant.Stammer

#print axioms RokickiConstant.Stammer.powerOrder_of_kernel
