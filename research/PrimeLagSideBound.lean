/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagSide
import research.PrimeLagSideScale

/-! # Uniform bounds on one-sided prime-anchored subwindows -/

open Finset Real Filter
namespace RokickiConstant.MarkedMoments.Lag

theorem sideSquare_of_errors (hv : weightedErrorLaw) : sideSquareLaw := by
  obtain ⟨W,hw,hs⟩ := hv
  obtain ⟨C,hc,hmain⟩ := mainWindowLaw_proof
  refine ⟨3084*C + 1,by positivity,fun A ↦ ?_⟩
  have hp : ∀ᶠ n in atTop, 0 ≤ W n := by
    filter_upwards [hw] with n h
    obtain ⟨E,he,_,hu⟩ := h
    exact (sum_nonneg fun m _ ↦ mul_nonneg (sq_nonneg _) (he m)).trans hu
  let B := A*2+2
  filter_upwards [hw,error_scales hp hs B,log_width B,log_power_le B,
    log_top.eventually_ge_atTop 257,eventually_gt_atTop 0,scale_bound]
      with n h herr hlh hle hl hn hscale d hd hD R hr hu H hh right
  obtain ⟨E,he,hv,hw⟩ := h
  have hl' : 1 ≤ log n := by linarith
  have hL : 0 < log n := by linarith
  have hH : (H:ℝ) ≤ (log n)^B := (Nat.cast_le.mpr hh).trans (width_range hl hd hD)
  have hy : n < oddPrime n := by
    have := Nat.add_two_le_nth_prime (n+1)
    unfold oddPrime
    omega
  have hq : cutoff n < oddPrime n := lt_of_le_of_lt (cutoff_small hn) hy
  have hh' : H ≤ oddPrime n :=
    le_trans (by exact_mod_cast hH.trans hle : H ≤ n) hy.le
  have hR := (Nat.pow_le_pow_left hu 2).trans (sixth_sq n)
  have h₁ := side_finite n H R right hR hq hh' he hv hw (hmain R H)
  let c := testScale (oddPrime n) (oddPrime (2*n))
  have h₂ : 1 + log R + (1 + log H)^2 ≤ 3*log n := by
    linarith only [log_cutoff hn hr hu,hl',hlh H hH]
  have h₃ := (Nat.cast_le.mpr hh).trans (width_bounds hl' hd).2
  have h₄ : 0 ≤ c := by unfold c testScale; positivity
  change c * log n ≤ 2 at hscale
  have h₅ : c^2*n*(C*H*(1+log R+(1+log H)^2)) ≤
      3084*C*(d:ℝ)^2*n := by
    calc
      _ ≤ c^2*n*(C*(257*(d:ℝ)^2*log n)*(3*log n)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₂ (by positivity) |>.trans
          (mul_le_mul_of_nonneg_right (by gcongr) (by positivity))) (by positivity)
      _ = 771*C*(d:ℝ)^2*n*(c*log n)^2 := by ring
      _ ≤ 771*C*(d:ℝ)^2*n*2^2 := by gcongr
      _ = _ := by ring
  refine h₁.trans ((add_le_add h₅ (herr H R hH hr hu)).trans ?_)
  have h₆ : (n:ℝ) ≤ (d:ℝ)^2*n :=
    le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_pow₀ (by exact_mod_cast hd))
  linarith only [h₆]

end RokickiConstant.MarkedMoments.Lag
#print axioms RokickiConstant.MarkedMoments.Lag.sideSquare_of_errors
