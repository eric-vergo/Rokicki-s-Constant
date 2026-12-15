/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.MixedSpacingTargets

/-! # From exponential precision to the actual mixed-return tolerance -/

open Filter Real
namespace RokickiConstant.MixedPower

theorem returnSpacing_of_size (h : shiftSpacingLaw) (hs : shiftSizeLaw) :
    returnSpacingLaw := by
  intro δ hδ
  obtain ⟨N,hN⟩ := eventually_atTop.mp hs
  have weaken (n m : ℕ) (hn : N ≤ n)
      (hh : shiftHit n m (1 / |(2:ℝ)^n - 3^m|^δ)) :
      shiftHit n m (1 / (2:ℝ)^((δ/2)*n)) := by
    obtain ⟨x,hx⟩ := hh
    refine ⟨x,hx.trans (one_div_le_one_div_of_le (by positivity) ?_)⟩
    rw [show δ/2*n = (n:ℝ)/2*δ by ring,rpow_mul (by norm_num)]
    exact rpow_le_rpow (by positivity) (hN n hn m) hδ.le
  filter_upwards [h _ (half_pos hδ),eventually_ge_atTop N] with n hh hn m a d e hc h₁ h₂
  exact hh m a d e hc (weaken _ _ hn h₁) (by
    simpa only [Nat.cast_add] using weaken (n+a) (m+e) (by omega) h₂)

end RokickiConstant.MixedPower

#print axioms RokickiConstant.MixedPower.returnSpacing_of_size
