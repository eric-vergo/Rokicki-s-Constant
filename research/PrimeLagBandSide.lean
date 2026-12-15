/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagBandShort

/-! # A logarithmic square times a quadratic width bound on the unscaled fourth moment -/

open Finset Real Filter
namespace RokickiConstant.MarkedMoments.Lag.Band

theorem sideFourth_of_rate (hr : anchorRate 4) : sideFourthLaw := by
  obtain ⟨C,hC,k,hc⟩ := anchorMomentLaw_proof
  refine ⟨4*C+1,by positivity,fun A ↦ ?_⟩
  filter_upwards [raw_compare hr A,short_anchor A C hC k hc,log_top.eventually_ge_atTop 1]
    with n he ht hl H hh right
  have h₁ : 1 ≤ (H:ℝ)+log n := hl.trans (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have h₂ : 1 ≤ (log n)^2 * (H+log n)^2 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hl) (one_le_pow₀ h₁)
  by_cases h : 2 ≤ H
  · refine (he H hh right).trans ?_
    have h₃ := mul_le_mul_of_nonneg_left (ht H h hh) (Nat.cast_nonneg (α := ℝ) n)
    have h₄ := le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) n) h₂
    linarith only [h₃,h₄]
  have hz (p : ℕ) : rawSide n H right p = 0 := by
    interval_cases H
    · simp [rawSide]
    simp [rawSide,show Ioc 0 1 = ({1} : Finset ℕ) by decide,turnRe]
  simp only [hz,zero_pow (by decide : 4 ≠ 0),sum_const_zero]
  positivity

end RokickiConstant.MarkedMoments.Lag.Band
#print axioms RokickiConstant.MarkedMoments.Lag.Band.sideFourth_of_rate
