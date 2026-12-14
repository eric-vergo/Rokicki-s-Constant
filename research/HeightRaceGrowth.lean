/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.HeightRaceTargets
import research.RaceGuard

/-! # Rounding a fourth-root cutoff and an exponential width -/

open Filter Real Topology
namespace RokickiConstant.Stammer

theorem raceWidth_top {b : ℝ} (hb : 0 < b) : Tendsto (raceWidth b) atTop atTop :=
  tendsto_exp_atTop.comp ((tendsto_sqrt_atTop.comp
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).const_mul_atTop hb)

theorem raceCutoff_pos (x : ℕ) : 0 < raceCutoff x := Nat.ceil_pos.mpr (exp_pos _)

private theorem log_cutoff_bounds (x : ℕ) (hx : 1 ≤ x) :
    log x / 4 ≤ log (raceCutoff x) ∧ log (raceCutoff x) ≤ log 2 + log x / 4 := by
  have hl := log_nonneg (show (1 : ℝ) ≤ x by exact_mod_cast hx)
  constructor
  · simpa [raceCutoff] using log_le_log (exp_pos _) (Nat.le_ceil (exp (log x / 4)))
  · have hp : (0 : ℝ) < raceCutoff x := by exact_mod_cast raceCutoff_pos _
    have he : (raceCutoff x : ℝ) ≤ 2 * exp (log x / 4) := by
      unfold raceCutoff
      linarith [Nat.ceil_lt_add_one (exp_pos (log x / 4)).le,
        one_le_exp (show 0 ≤ log x / 4 by positivity)]
    simpa [log_mul] using log_le_log hp he

theorem log_cutoff_ratio :
    Tendsto (fun x : ℕ ↦ log (raceCutoff x) / log x) atTop (𝓝 (1/4)) := by
  have hh := (tendsto_const_nhds (x := log 2)).div_atTop
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have ht := hh.add_const (1/4)
  rw [zero_add] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with x hx
    have hl := log_pos (show (1 : ℝ) < x by exact_mod_cast (show 1 < x from hx))
    rw [le_div_iff₀ hl]
    linarith [(log_cutoff_bounds x (by omega)).1]
  · filter_upwards [eventually_ge_atTop 2] with x hx
    have hl := log_pos (show (1 : ℝ) < x by exact_mod_cast (show 1 < x from hx))
    refine (div_le_div_of_nonneg_right (log_cutoff_bounds x (by omega)).2 hl.le).trans_eq ?_
    dsimp only [Function.comp_apply]
    field_simp

theorem log_width_ratio {b : ℝ} (hb : 0 < b) :
    Tendsto (fun x : ℕ ↦ (1 + log ((4 * ⌈raceWidth b x⌉₊ : ℕ) : ℝ)) / log x)
      atTop (𝓝 0) := by
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have he := ((tendsto_const_nhds (x := 1 + log 8)).div_atTop ht).add
    ((tendsto_const_nhds (x := b)).div_atTop (tendsto_sqrt_atTop.comp ht))
  rw [add_zero] at he
  refine squeeze_zero' ?_ ?_ he
  · filter_upwards [eventually_ge_atTop 1] with x hx
    have hp : 0 < ⌈raceWidth b x⌉₊ := Nat.ceil_pos.mpr (exp_pos _)
    exact div_nonneg (add_nonneg zero_le_one (log_nonneg
      (by exact_mod_cast (show 1 ≤ 4 * ⌈raceWidth b x⌉₊ by omega))))
      (log_nonneg (by exact_mod_cast hx))
  · filter_upwards [eventually_ge_atTop 2] with x hx
    have hl := log_pos (show (1 : ℝ) < x by exact_mod_cast (show 1 < x from hx))
    have hs := sqrt_pos.mpr hl
    have hp : 0 < ⌈raceWidth b x⌉₊ := Nat.ceil_pos.mpr (exp_pos _)
    have hw : 1 ≤ raceWidth b x := one_le_exp (by positivity)
    have hm : ((4 * ⌈raceWidth b x⌉₊ : ℕ) : ℝ) ≤ 8 * raceWidth b x := by
      push_cast
      linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ raceWidth b x)]
    have hu := log_le_log (by positivity) hm
    rw [log_mul (by norm_num) (by positivity), raceWidth, log_exp] at hu
    dsimp only [Function.comp_apply]
    refine (div_le_div_of_nonneg_right (add_le_add_right hu 1) hl.le).trans_eq ?_
    field_simp
    nlinarith [congrArg (fun t ↦ b * t) (sq_sqrt hl.le)]

theorem race_scale_bounds {b : ℝ} (hb : 0 < b) :
    ∀ᶠ x : ℕ in atTop, let T := raceWidth b x
      let R := raceCutoff x
      5 ≤ T ∧ 2 * log x ≤ T ∧ exp 2 * (1 + log R) ≤ T ∧
        (R : ℝ)^2 * T^12 ≤ x ∧ ⌈T⌉₊ ≤ x ∧ 1 + 2 * (⌈T⌉₊ : ℝ) ≤ T^2 := by
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 2, (raceWidth_top hb).eventually_ge_atTop 5,
    ht.eventually_ge_atTop (8 * log 2), ht.eventually_ge_atTop 1,
    (tendsto_sqrt_atTop.comp ht).eventually_ge_atTop (48*b),
    GapWords.eventually_log_le_exp_sqrt 2 b hb,
    GapWords.eventually_log_le_exp_sqrt (2 * exp 2) b hb]
    with x hx hT hlog hlog' hs hl hL
  change 8 * log 2 ≤ log x at hlog
  change 1 ≤ log x at hlog'
  change 48*b ≤ sqrt (log x) at hs
  have hp : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hr : (0 : ℝ) < raceCutoff x := by exact_mod_cast raceCutoff_pos _
  have hub := (log_cutoff_bounds x (by omega)).2
  have haux : 12 * (b * sqrt (log x)) ≤ log x / 4 := by
    nlinarith [mul_le_mul_of_nonneg_right hs (sqrt_nonneg (log x)),
      sq_sqrt (by linarith : 0 ≤ log x)]
  have hT' : 1 ≤ raceWidth b x := by linarith
  have hc : (raceCutoff x : ℝ)^2 * (raceWidth b x)^12 ≤ x := by
    rw [← log_le_log_iff (by positivity) hp, log_mul (by positivity) (by positivity),
      log_pow, log_pow, raceWidth, log_exp]
    push_cast
    linarith
  refine ⟨hT,hl,?_,hc,?_,?_⟩
  · refine le_trans ?_ hL
    rw [mul_assoc, mul_left_comm 2]
    exact mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le
  · apply Nat.ceil_le.mpr
    have h₁ : (1 : ℝ) ≤ raceCutoff x := by exact_mod_cast raceCutoff_pos x
    exact ((le_self_pow₀ hT' (by decide : (12 : ℕ) ≠ 0)).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ h₁))).trans hc
  · have hceil := Nat.ceil_lt_add_one (show 0 ≤ raceWidth b x by linarith)
    nlinarith

end RokickiConstant.Stammer
