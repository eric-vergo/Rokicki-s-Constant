/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeSwitchAffinePrefixTargets
import research.PrimeLagScale

/-! # The affine switch bound for a prefix at all short lags -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Switch.Affine
open Template

theorem affinePrefixLaw_of_affine (h : affineLaw) : affinePrefixLaw := by
  obtain ⟨c,hc,hs⟩ := h
  refine ⟨c/2,by positivity,?_⟩
  intro p r q m hp hq hm y A hA
  specialize hs p r q m hp hq hm
  have ht : Tendsto (fun N : ℕ ↦ N/2) atTop atTop := by
    refine tendsto_atTop.2 fun k ↦ ?_
    filter_upwards [eventually_ge_atTop (2*k)] with n hn
    omega
  filter_upwards [ht.eventually (hs (2*A) (by positivity)),
    ht.eventually (log_top.eventually_ge_atTop 3),eventually_ge_atTop 6]
    with N hu hl hn d hd hD a ha
  let n := N/2
  change 3 ≤ log n at hl
  have hp : 0 < n := by unfold n; omega
  have hl₀ : 0 < log n := by linarith
  have h₀ : 0 < (N:ℝ) := by positivity
  have h₁ := Real.log_le_log h₀ (show (N:ℝ) ≤ 3*n by exact_mod_cast (show N ≤ 3*n by
    unfold n; omega))
  rw [Real.log_mul (by norm_num) (by positivity)] at h₁
  have hl' : log N ≤ 2*log n := by
    linarith only [hl,h₁,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]
  have h₂ : (d:ℝ) ≤ (log n)^(2*A) := by
    rw [Real.rpow_mul hl₀.le,Real.rpow_two]
    refine hD.trans (Real.rpow_le_rpow (log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))) ?_ hA)
    nlinarith only [hl,hl']
  have h₃ : sqrt (log N) ≤ 2*sqrt (log n) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt hl₀.le]
    linarith only [hl',hl]
  have h₄ : count y n n d a ≤ count y 0 N d a := by
    refine card_le_card (filter_subset_filter _ ?_)
    intro i hi
    have := mem_Ico.mp hi
    apply mem_Ico.mpr
    unfold n at *
    omega
  refine le_trans ?_ ((hu d hd h₂ a ha).trans (Nat.cast_le.mpr h₄))
  apply exp_monotone
  change _ ≤ c * sqrt (log n)
  linarith only [mul_le_mul_of_nonneg_left h₃ hc.le]

end RokickiConstant.MarkedMoments.Lag.Switch.Affine
#print axioms RokickiConstant.MarkedMoments.Lag.Switch.Affine.affinePrefixLaw_of_affine
