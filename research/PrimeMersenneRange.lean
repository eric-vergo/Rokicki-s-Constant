/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeMersenneDiscrepancy
import research.PrimeLagScale
import research.external.StammerDiscrepancy

/-! # Moving periods at the prime race discrepancy scale -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Switch.Affine
open Template Stammer

private theorem cube_small (κ : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ P : ℕ, (P:ℝ) ≤ exp (κ*sqrt (log n)) →
      28*(P:ℝ)^3 ≤ (n:ℝ)/12 := by
  have ht := tendsto_sqrt_atTop.comp log_top
  filter_upwards [ht.eventually_ge_atTop (log 336),ht.eventually_ge_atTop (1+3*κ),
    log_top.eventually_ge_atTop 0,eventually_gt_atTop 0] with n h₁ h₂ h₀ hn P hp
  change log 336 ≤ sqrt (log n) at h₁
  change 1+3*κ ≤ sqrt (log n) at h₂
  have h₃ : 336 * exp (κ*sqrt (log n))^3 ≤ n := by
    rw [← exp_nat_mul,← Real.exp_log (by norm_num : (0:ℝ)<336),← exp_add]
    apply (Real.le_log_iff_exp_le (by positivity)).mp
    push_cast
    linarith only [h₁,mul_le_mul_of_nonneg_right h₂ (sqrt_nonneg (log n)),sq_sqrt h₀]
  linarith only [h₃,pow_le_pow_left₀ (Nat.cast_nonneg _) hp 3]

private theorem discrepancy_small {C c : ℝ} (hC : 0 < C) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ P : ℕ, (P:ℝ) ≤ exp (c/2*sqrt (log n)) →
      2*P*(C*Erdos696.swError c (2*n)) ≤ (n:ℝ)/12 := by
  have ht := tendsto_sqrt_atTop.comp log_top
  filter_upwards [ht.eventually_ge_atTop (log (48*C)/(c/2)),eventually_gt_atTop 0]
    with n hs hn P hp
  change log (48*C)/(c/2) ≤ sqrt (log n) at hs
  have h₁ := (div_le_iff₀ (by positivity : 0<c/2)).mp hs
  have h₂ : sqrt (log n) ≤ sqrt (log (2*(n:ℝ))) :=
    sqrt_le_sqrt (log_le_log (by positivity) (by linarith))
  have h₃ : 48*C*(P:ℝ)*exp (-c*sqrt (log (2*n))) ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hp (by positivity)) (by positivity)) ?_
    rw [← exp_log (by positivity : 0 < 48*C),← exp_add,← exp_add,exp_le_one_iff]
    linarith only [h₁,mul_le_mul_of_nonneg_left h₂ hc.le]
  rw [Erdos696.swError]
  linarith only [mul_le_mul_of_nonneg_right h₃ (Nat.cast_nonneg (α := ℝ) n)]

theorem discrepancy_range :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ P : ℕ, (P:ℝ) ≤ exp (κ*sqrt (log n)) →
      ∃ E : ℝ, (∀ j ≤ 2*n, |excess 0 j| ≤ E) ∧ 2*P*E+28*(P:ℝ)^3 ≤ (n:ℝ)/6 := by
  obtain ⟨C,c,hC,hc,h⟩ := uniform_index_bound
  refine ⟨c/2,by positivity,?_⟩
  have he : Tendsto (fun n : ℕ ↦ 2*n) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun n ↦ by dsimp; omega) tendsto_id
  filter_upwards [he.eventually h,cube_small (c/2),discrepancy_small hC hc]
    with n hw hu hx P hp
  refine ⟨_,hw,?_⟩
  push_cast
  linarith only [hu P hp,hx P hp]

end RokickiConstant.MarkedMoments.Lag.Switch.Affine
#print axioms RokickiConstant.MarkedMoments.Lag.Switch.Affine.discrepancy_range
