/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.HeightRaceDensity
import research.HeightRaceGrowth

/-! # Explicit error control at the rounded exponential width -/

open Filter Real Topology
namespace RokickiConstant.Stammer

open MarkedMoments

private theorem height_cost_le {n H R x : ℕ} {T : ℝ} (hT : 1 ≤ T)
    (hn : 0 < n) (hr : 0 < R) (hx : (x : ℝ) ≤ n * T)
    (hL : exp 2 * (1 + log R) ≤ T) (hR : (R : ℝ)^2 * T^12 ≤ x)
    (hH : 1 + 2 * (H : ℝ) ≤ T^2) :
    logErrorCost n H R (x / T^8) ≤ 2 / T^3 + 1 / T^5 := by
  have ht : 0 < T := by linarith
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hr' : (1 : ℝ) ≤ R := by exact_mod_cast hr
  have hl := log_nonneg hr'
  have hH' : 1 + (H : ℝ) ≤ T^2 := by linarith [Nat.cast_nonneg (α := ℝ) H]
  have hv : (x : ℝ) / T^8 / n ≤ 1 / T^7 := by
    field_simp
    linarith
  have hs : (R : ℝ)^2 / n ≤ 1 / T^11 := by
    have h := hR.trans hx
    rw [show (12 : ℕ) = 11+1 from rfl, pow_succ T 11, ← mul_assoc] at h
    have hm := (mul_le_mul_iff_left₀ ht).mp h
    field_simp
    linarith
  have hm : (R : ℝ) / n ≤ 1 / T^11 :=
    (div_le_div_of_nonneg_right (le_self_pow₀ hr' (by decide : (2 : ℕ) ≠ 0)) hn'.le).trans hs
  unfold logErrorCost
  dsimp only
  rw [add_div, mul_div_right_comm (R : ℝ), ← mul_div_assoc ((R : ℝ)^2),
    mul_div_right_comm ((R : ℝ)^2)]
  calc
    _ ≤ T^2 * (T^2 * (1 / T^7 + 1 / T^11 * T^2) + T^4 * (1 / T^11 * T^2)) := by
      gcongr
    _ = _ := by field_simp; ring

theorem height_error_limit {b : ℝ} (hb : 0 < b) :
    Tendsto (fun n ↦ let x := oddPrime n
      logErrorCost n ⌈raceWidth b x⌉₊ (raceCutoff x) (x / (raceWidth b x)^8))
      atTop (𝓝 0) := by
  have ht := (raceWidth_top hb).comp oddPrime_strictMono.tendsto_atTop
  have hu := ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop
    ((tendsto_pow_atTop (by decide : (3 : ℕ) ≠ 0)).comp ht)).add
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      ((tendsto_pow_atTop (by decide : (5 : ℕ) ≠ 0)).comp ht))
  rw [add_zero] at hu
  refine squeeze_zero' ?_ ?_ hu
  · filter_upwards with n
    unfold logErrorCost raceWidth
    dsimp only
    positivity
  · filter_upwards [oddPrime_strictMono.tendsto_atTop.eventually (race_scale_bounds hb),
      height_index_density.eventually (lt_mem_nhds (by norm_num : (1 : ℝ)/2 < 1)),
      eventually_ge_atTop 1] with n hs hd hn
    obtain ⟨ht',hl,hL,hR,_,hH⟩ := hs
    have hp : (0 : ℝ) < oddPrime n := by exact_mod_cast (prime_oddPrime n).pos
    have hx : (oddPrime n : ℝ) ≤ n * raceWidth b (oddPrime n) := by
      have h := (lt_div_iff₀ hp).mp hd
      exact le_trans (by linarith : (oddPrime n : ℝ) ≤ n * (2 * log (oddPrime n)))
        (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _))
    exact height_cost_le (by linarith) hn (raceCutoff_pos _) hx hL hR hH

end RokickiConstant.Stammer
