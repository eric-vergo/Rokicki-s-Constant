/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.MixedClusterTargets

/-! # Full-height transfer, with both scale hypotheses explicit -/

open Filter Real
namespace RokickiConstant.MixedPower

theorem mixedBox_of_size (h : mixedClusterLaw) (hs : jointSizeLaw) : mixedBoxLaw := by
  intro δ hδ
  let C := ⌈32/δ⌉₊
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h C)
  filter_upwards [hs,eventually_ge_atTop (C*(N+1))] with H hH hlarge n m he k F hF
  have hC : 32 ≤ δ*C := by
    rw [mul_comm]
    exact (div_le_iff₀ hδ).mp (Nat.le_ceil _)
  have hk : N+1 ≤ k := by
    apply (Nat.le_floor ?_ : N+1 ≤ ⌊δ*H/16⌋₊)
    have hh : (C:ℝ)*(N+1) ≤ H := by exact_mod_cast hlarge
    push_cast
    linarith [mul_le_mul_of_nonneg_left hh hδ.le,
      mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ (N:ℝ)+1)]
  have hbound : H ≤ C*k := by
    have hu : δ*H/16 < (k:ℝ)+1 := Nat.lt_floor_add_one _
    have hk' : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    have hv : (H:ℝ) ≤ C*k := by
      apply le_of_mul_le_mul_left _ hδ
      linarith [mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg k)]
    exact_mod_cast hv
  have hw (i j : ℕ) (hh : H ≤ max i j)
      (hhit : shiftHit i j (1 / |(2:ℝ)^i-3^j|^δ)) :
      shiftHit i j (1 / (2:ℝ)^(8*k)) := by
    obtain ⟨x,hx⟩ := hhit
    refine ⟨x,hx.trans (one_div_le_one_div_of_le (by positivity) ?_)⟩
    apply le_trans _ (rpow_le_rpow (by positivity) (hH i j hh) hδ.le)
    rw [← rpow_mul (by norm_num),← rpow_natCast]
    apply rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    linarith [show (k:ℝ) ≤ δ*H/16 from Nat.floor_le (by positivity)]
  refine hN k (by omega) n m (by omega) F ?_
  intro w hw'
  obtain ⟨hi,hj,hh⟩ := hF w hw'
  exact ⟨hi,hj,hw _ _ (by omega) hh⟩

end RokickiConstant.MixedPower

#print axioms RokickiConstant.MixedPower.mixedBox_of_size
