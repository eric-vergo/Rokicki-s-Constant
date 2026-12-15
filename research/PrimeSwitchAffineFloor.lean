/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeSwitchAffineTargets

/-! # A close integral-affine return preserves the binary floor -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Switch.Affine
open Template

private theorem separator {X Y D : ℝ} {j k : ℤ} (hd : 1 ≤ D)
    (he : Y = D*X-2*j) (ht : D*|Y-X| < 1)
    (hk : (X < k ∧ (k:ℝ) ≤ Y) ∨ (Y < k ∧ (k:ℝ) ≤ X)) :
    |(D-1)*k - 2*j| < 1 := by
  have ha : 0 ≤ D-1 := by linarith
  rcases hk with ⟨hx,hy⟩ | ⟨hy,hx⟩
  · rw [abs_of_nonneg (by linarith : 0 ≤ Y-X)] at ht
    rw [abs_lt]
    constructor <;> linarith [mul_le_mul_of_nonneg_left hx.le ha,
      mul_le_mul_of_nonneg_left hy ha]
  rw [abs_of_nonpos (by linarith : Y-X ≤ 0)] at ht
  rw [abs_lt]
  constructor <;> linarith [mul_le_mul_of_nonneg_left hy.le ha,
    mul_le_mul_of_nonneg_left hx ha]

theorem floorLaw_proof : floorLaw := by
  intro X P j Y ht
  have hd : 1 ≤ (2:ℝ)^P := one_le_pow₀ (by norm_num)
  have hz (k : ℤ) (hk : (X < k ∧ (k:ℝ) ≤ Y) ∨ (Y < k ∧ (k:ℝ) ≤ X)) : False := by
    have h₁ := separator (X := X) (Y := Y) (j := j) hd rfl ht hk
    have h₂ : |((2:ℤ)^P-1)*k - 2*j| < 1 := by exact_mod_cast h₁
    have h₃ : ((2:ℤ)^P-1)*k - 2*j = 0 := by have := abs_lt.mp h₂; omega
    have h₄ : ((2:ℝ)^P-1)*k - 2*j = 0 := by exact_mod_cast h₃
    have he : Y-k = (2:ℝ)^P * (X-k) := by unfold Y; linarith only [h₄]
    rcases hk with ⟨hx,hy⟩ | ⟨hy,hx⟩
    · linarith only [he,hy,mul_neg_of_pos_of_neg (by positivity : 0 < (2:ℝ)^P) (sub_neg.mpr hx)]
    linarith only [he,hy,mul_nonneg (by positivity : 0 ≤ (2:ℝ)^P) (sub_nonneg.mpr hx)]
  by_contra hne
  rcases lt_or_gt_of_ne hne with h|h
  · exact hz ⌊Y⌋ (.inl ⟨(Int.floor_lt.mp h),Int.floor_le Y⟩)
  exact hz ⌊X⌋ (.inr ⟨(Int.floor_lt.mp h),Int.floor_le X⟩)

end RokickiConstant.MarkedMoments.Lag.Switch.Affine
#print axioms RokickiConstant.MarkedMoments.Lag.Switch.Affine.floorLaw_proof
