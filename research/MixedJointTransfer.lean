/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.MixedJointTargets

/-! # Full-height transfer, with both scale hypotheses explicit -/

open Filter Real
namespace RokickiConstant.MixedPower

theorem jointSpacing_of_size (h : paddedSpacingLaw) (hs : jointSizeLaw) : jointSpacingLaw := by
  intro δ hδ
  let C := ⌈16/δ⌉₊
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h C)
  filter_upwards [hs,eventually_ge_atTop (C*(N+1))] with H hH hlarge n m a d e he hc h₁ h₂
  let k := ⌊δ*H/8⌋₊
  have hC : 16 ≤ δ*C := by
    rw [mul_comm]
    exact (div_le_iff₀ hδ).mp (Nat.le_ceil _)
  have hk : N+1 ≤ k := by
    apply (Nat.le_floor ?_ : N+1 ≤ ⌊δ*H/8⌋₊)
    have hh : (C:ℝ)*(N+1) ≤ H := by exact_mod_cast hlarge
    push_cast
    linarith [mul_le_mul_of_nonneg_left hh hδ.le,
      mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ (N:ℝ)+1)]
  have hbound : H ≤ C*k := by
    have hu : δ*H/8 < (k:ℝ)+1 := Nat.lt_floor_add_one _
    have hk' : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    have hv : (H:ℝ) ≤ C*k := by
      apply le_of_mul_le_mul_left _ hδ
      linarith [mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg k)]
    exact_mod_cast hv
  have hw (i j : ℕ) (hh : H ≤ max i j)
      (hhit : shiftHit i j (1 / |(2:ℝ)^i-3^j|^δ)) :
      shiftHit i j (1 / (2:ℝ)^(4*k)) := by
    obtain ⟨x,hx⟩ := hhit
    refine ⟨x,hx.trans (one_div_le_one_div_of_le (by positivity) ?_)⟩
    apply le_trans _ (rpow_le_rpow (by positivity) (hH i j hh) hδ.le)
    rw [← rpow_mul (by norm_num),← rpow_natCast]
    apply rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    linarith [show (k:ℝ) ≤ δ*H/8 from Nat.floor_le (by positivity)]
  exact hN k (by omega) n m a d e (by omega) hc
    (hw n (m+d) (by omega) h₁) (hw (n+a) (m+e) (by omega) h₂)

end RokickiConstant.MixedPower

#print axioms RokickiConstant.MixedPower.jointSpacing_of_size
