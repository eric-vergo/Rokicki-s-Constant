/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PowerScaleTargets

/-! # Bounding the four primitive terms at the chosen width -/

open Real
namespace RokickiConstant.MarkedMoments

private theorem polynomial_cost {S h L : ℝ} (hs : 0 < S) (hh : 0 < h) (hl : 1 ≤ L)
    (ha : L^6 ≤ h) (hb : h * L^6 ≤ S) :
    L^6 * (8*S^6 + 256*S^3*h^4 + 576*S^4*h^3 + 160*S^5*h^2) ≤
      1000 * S^6 * h := by
  have hle : h ≤ S :=
    le_trans (le_mul_of_one_le_right hh.le (one_le_pow₀ hl)) hb
  have h₁ := mul_le_mul_of_nonneg_left ha (show 0 ≤ S^6 by positivity)
  have h₂ := mul_le_mul_of_nonneg_left
    (mul_le_mul hb (pow_le_pow_left₀ hh.le hle 2) (sq_nonneg _) hs.le)
    (show 0 ≤ S^3*h by positivity)
  have h₃ := mul_le_mul_of_nonneg_left (mul_le_mul hb hle hh.le hs.le)
    (show 0 ≤ S^4*h by positivity)
  have h₄ := mul_le_mul_of_nonneg_left hb (show 0 ≤ S^5*h by positivity)
  linarith only [h₁,h₂,h₃,h₄]

private theorem cube_root_cube {x : ℝ} (hx : 0 ≤ x) : (x ^ (1/3 : ℝ))^3 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

private theorem frame_height {X S h : ℝ} (hx : 1 ≤ X) (hs : 0 < S)
    (hsx : S^6 = X) (hh : 0 < h) (hl : 1 ≤ log X) (ha : log X ^ 6 ≤ h)
    (hb : h * log X ^ 6 ≤ S) :
    log X ^ 2 * primitiveScale (2*X) (8*h^2) ≤ 16000 * S^6 * h ∧
    log X ^ 2 * (2 * sqrt (2*X) * log (2*X) * (8*h^2)^2) ≤ 512 * S^6 * h := by
  have hx' : 0 < X := by linarith
  have hl' : 0 < log X := by linarith
  have hm : 1 ≤ log (2*X) :=
    hl.trans (log_le_log hx' (by linarith))
  have hu : log (2*X) ≤ 2 * log X := by
    rw [log_mul (by norm_num) hx'.ne']
    linarith [log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have ht : (2*X) ^ (1/3 : ℝ) ≤ 2*S^2 := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp
    rw [cube_root_cube (by positivity)]
    linarith
  have hv : sqrt (2*X) ≤ 2*S^3 := by
    rw [sqrt_le_iff]
    exact ⟨by positivity, by linarith⟩
  have hw : sqrt (8*h^2) ≤ 3*h := by
    rw [sqrt_le_iff]
    exact ⟨by positivity, by nlinarith⟩
  have ht' : sqrt (log (2*X)) ≤ 2*log X := by
    rw [sqrt_le_iff]
    exact ⟨by positivity, by nlinarith⟩
  constructor
  · unfold primitiveScale
    dsimp only
    calc
      _ ≤ log X ^ 2 * ((4*(2*X) + 2*(2*S^3)*(8*h^2)^2 +
          6*(2*S^2)^2*(8*h^2*(3*h)) + 5*((2*S^3)*(2*S^2))*(8*h^2)) *
          ((2*log X)^3 * (2*log X))) := by gcongr
      _ = 16 * (log X ^ 6 * (8*S^6 + 256*S^3*h^4 + 576*S^4*h^3 + 160*S^5*h^2)) := by
        rw [← hsx]
        ring
      _ ≤ _ := by linarith only [polynomial_cost hs hh hl ha hb]
  · have hle : h ≤ S := le_trans (le_mul_of_one_le_right hh.le (one_le_pow₀ hl)) hb
    have hb' : h * log X ^ 3 ≤ S :=
      le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (by decide : 3 ≤ 6)) hh.le) hb
    have he := mul_le_mul_of_nonneg_left
      (mul_le_mul hb' (pow_le_pow_left₀ hh.le hle 2) (sq_nonneg _) hs.le)
      (show 0 ≤ S^3*h by positivity)
    calc
      _ ≤ log X ^ 2 * (2 * (2*S^3) * (2*log X) * (8*h^2)^2) := by gcongr
      _ ≤ _ := by linarith only [he]

theorem powerCost_le_scaled {X S h C K : ℝ} (hK : 0 < K) (hx : 1 ≤ X) (hs : 0 < S) (hsx : S^6 = X)
    (hh : 0 < h) (hl : 1 ≤ log X) (ha : log X ^ 6 ≤ h) (hb : h * log X ^ 6 ≤ S)
    (hc : 0 ≤ C) (hcl : 64 * (32000 * C + 512) * K^2 ≤ log X) :
    powerCost C X (h^2) ≤ h^2 * X / (16 * (K * log X) ^ 2) := by
  obtain ⟨hf,hg⟩ := frame_height hx hs hsx hh hl ha hb
  have hl' : 0 < log X := by linarith
  have hr : sqrt (2*h^2) ≤ 2*h := by
    rw [sqrt_le_iff]
    exact ⟨by positivity, by nlinarith⟩
  unfold powerCost
  have hx' : 0 < X := by linarith
  have hm : 0 < log (2*X) := log_pos (by linarith)
  have hp : 0 ≤ primitiveScale (2*X) (8*h^2) := by
    unfold primitiveScale
    positivity
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr
    (show (0 : ℝ) ≤ 2 by norm_num)) (by positivity)) ?_
  rw [← mul_div_assoc, div_le_div_iff₀ hl' (by positivity)]
  rw [hsx] at hf hg
  linarith only [mul_le_mul_of_nonneg_left hf (show 0 ≤ C*h*K^2 by positivity),
    mul_le_mul_of_nonneg_left hg (show 0 ≤ h*K^2 by positivity), mul_le_mul_of_nonneg_left hcl
      (show 0 ≤ h^2 * X by positivity)]

theorem powerCost_le {X S h C : ℝ} (hx : 1 ≤ X) (hs : 0 < S) (hsx : S^6 = X)
    (hh : 0 < h) (hl : 1 ≤ log X) (ha : log X ^ 6 ≤ h) (hb : h * log X ^ 6 ≤ S)
    (hc : 0 ≤ C) (hcl : 64 * (32000 * C + 512) ≤ log X) :
    powerCost C X (h^2) ≤ h^2 * X / (16 * log X ^ 2) := by
  simpa using powerCost_le_scaled (by norm_num : (0:ℝ) < 1) hx hs hsx hh hl ha hb hc (by simpa)

end RokickiConstant.MarkedMoments
