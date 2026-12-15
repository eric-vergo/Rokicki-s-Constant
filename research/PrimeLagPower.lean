/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagPowerEnergy
import research.PrimeLagShell

/-! # Separating both signs after the higher-moment estimate -/

open Filter Real
namespace RokickiConstant.MarkedMoments.Lag

private theorem width_upper {A n d : ℕ} (hd : 0 < d) (hl : 257 ≤ log n)
    (hr : (d:ℝ) ≤ (log n)^A) :
    (32:ℝ) * d^2 ≤ lagWidth n d ∧ (lagWidth n d : ℝ) ≤ (log n)^(A*2+2) := by
  have hl' : 1 ≤ log n := by linarith
  obtain ⟨ha,hb⟩ := width_bounds hl' hd
  constructor
  · refine le_trans ?_ ha
    nlinarith only [mul_le_mul_of_nonneg_left hl' (sq_nonneg (d:ℝ)),sq_nonneg (d:ℝ)]
  · refine hb.trans ?_
    rw [pow_add,pow_mul]
    calc
      _ ≤ log n * ((log n)^A)^2 * log n := by gcongr
      _ = _ := by ring

theorem power_of_progressions (hv : lagProgressions) : primeLagPowerLaw := by
  intro ε hε
  have hm := uniform_of_progressions hv
  obtain ⟨V,hv,hs⟩ := hv
  obtain ⟨c,hc,he⟩ := lagPowerEnergyLaw_proof ε hε
  refine ⟨c/4,by positivity,fun A _ ↦ ?_⟩
  let B := ⌈A⌉₊
  let m := ⌈2+ε⌉₊
  have hz := ((hs (B*m)).const_mul 4).add ((log_power_small (B*m+B)).const_mul 2)
  simp only [mul_zero,add_zero] at hz
  filter_upwards [hm (B*2+2), hv,he,log_top.eventually_ge_atTop 257,
    log_power_le (B*2+2),log_power_le B,cutoff_top.eventually_ge_atTop 4,
    hz.eventually_le_const hc,eventually_gt_atTop 0]
      with n hw hq h hl hn hn' hr hz' hn₀ d hd hD a ha
  have hl' : 1 ≤ log n := by linarith
  have hL : (d:ℝ) ≤ (log n)^B := hD.trans (by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hl' (Nat.le_ceil _))
  have hx : (d:ℝ)^(2+ε) ≤ (log n)^(B*m) := by
    rw [pow_mul]
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hL m)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd) (Nat.le_ceil _)
  obtain ⟨hs₁,hs₂⟩ := width_upper hd hl hL
  have hnd : 32*d^2 ≤ n := by exact_mod_cast hs₁.trans (hs₂.trans hn)
  have hu := h d hd hnd (hw _ (width_pos hl' hd) hs₂)
  have hd' : d ≤ n := by exact_mod_cast hL.trans hn'
  have hb := balance hr hd' ha hq
  have hv' : 0 ≤ V n := by
    obtain ⟨E,hE,_,he⟩ := hq
    exact (Finset.sum_nonneg fun _ _ ↦ hE _).trans he
  rw [← mul_div_assoc,← mul_div_assoc,← add_div,div_le_iff₀ (by positivity),pow_add] at hz'
  have hsmall : 4 * ((d:ℝ)^(2+ε) * V n) + 2 * ((d:ℝ)^(2+ε) * d) ≤ c*n := by
    refine le_trans ?_ hz'
    gcongr
  linarith only [hu,hsmall,mul_le_mul_of_nonneg_left hb (show 0 ≤ (d:ℝ)^(2+ε) by positivity)]

end RokickiConstant.MarkedMoments.Lag
#print axioms RokickiConstant.MarkedMoments.Lag.power_of_progressions
