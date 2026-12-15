/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagBalance
import research.GapPrimeScale

/-! # Shell density, modulus cutoff and polynomial logarithmic scales -/

open Real Filter Topology
namespace RokickiConstant.MarkedMoments.Lag
open GapCarry

noncomputable def cutoff (n : ℕ) := ⌊(n : ℝ) ^ ((1:ℝ)/3)⌋₊
noncomputable def density (n : ℕ) := mainScale n (oddPrime n) (oddPrime (2*n))

theorem log_top : Tendsto (fun n : ℕ ↦ log n) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem cutoff_top : Tendsto cutoff atTop atTop :=
  tendsto_nat_floor_atTop.comp
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop)

theorem log_power_ratio (A : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (fun n : ℕ ↦ (log n)^A / (n:ℝ)^θ) atTop (𝓝 0) := by
  simpa only [Function.comp_def,Real.rpow_natCast] using
    ((isLittleO_log_rpow_rpow_atTop (A:ℝ) hθ).tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R:=ℝ)))

theorem log_power_small (A : ℕ) :
    Tendsto (fun n : ℕ ↦ (log n)^A / n) atTop (𝓝 0) := by
  simpa using log_power_ratio A (θ:=1) zero_lt_one

theorem log_power_le (A : ℕ) :
    ∀ᶠ n : ℕ in atTop, (log n)^A ≤ n := by
  filter_upwards [(log_power_small A).eventually_le_const zero_lt_one,eventually_gt_atTop 0]
    with n hn hn'
  simpa using (div_le_iff₀ (by positivity : 0 < (n:ℝ))).mp hn

theorem cutoff_ratio :
    Tendsto (fun n : ℕ ↦ log (cutoff n) / log n) atTop (𝓝 (1/3)) := by
  have ht := tendsto_nat_floor_div_atTop.comp
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop)
  have hh := ((ht.log one_ne_zero).div_atTop log_top).add_const (1/3)
  rw [zero_add] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop 1,cutoff_top.eventually_gt_atTop 0] with n hn hr
  have hl := log_pos (show 1 < (n:ℝ) by exact_mod_cast hn)
  change log ((cutoff n:ℝ) / (n:ℝ)^((1:ℝ)/3)) / log n + 1/3 = _
  rw [log_div (by positivity) (by positivity),log_rpow (by positivity)]
  field_simp
  ring

private theorem odd_ratio (k : ℕ) (hk : 0 < k) :
    Tendsto (fun n : ℕ ↦ (oddPrime (k*n) : ℝ) / (n * log n)) atTop (𝓝 k) := by
  have ht : Tendsto (fun n ↦ k*n+1) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun n ↦ (Nat.le_mul_of_pos_left n hk).trans
      (Nat.le_succ _)) tendsto_id
  refine scale_transport prime_scale ht (by positivity) ?_
  have h := ((tendsto_const_nhds (x := (1:ℝ))).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_add (k:ℝ)
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  push_cast
  field_simp

theorem density_limit :
    Tendsto (fun n ↦ density n * log n) atTop (𝓝 1) := by
  have h := ((odd_ratio 2 (by decide)).sub (odd_ratio 1 (by decide))).inv₀ (by norm_num)
  norm_num only [Nat.cast_one,Nat.cast_ofNat,one_mul,show (2:ℝ)-1=1 by norm_num,inv_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with n hn
  have hl := log_pos (show 1 < (n:ℝ) by exact_mod_cast hn)
  have hp := oddPrime_strictMono (show n < 2*n by omega)
  have hp' : 0 < (oddPrime (2*n):ℝ) - oddPrime n := sub_pos.mpr (by exact_mod_cast hp)
  rw [density,mainScale,testScale,interval_count,Nat.cast_sub hp.le,← sub_div]
  field_simp

theorem main_limit :
    Tendsto (fun n ↦ density n * log (cutoff n)) atTop (𝓝 (1/3)) := by
  have h := density_limit.mul cutoff_ratio
  rw [one_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with n hn
  have hl := log_pos (show 1 < (n:ℝ) by exact_mod_cast hn)
  field_simp

theorem width_limit {A : ℕ} {H : ℕ → ℕ}
    (hh : ∀ᶠ n : ℕ in atTop, 0 < H n ∧ (H n:ℝ) ≤ (log n)^A) :
    Tendsto (fun n ↦ density n * (1 + log ((4 * H n : ℕ):ℝ))) atTop (𝓝 0) := by
  have h₁ := (tendsto_const_nhds (x := 1 + log 4)).div_atTop log_top
  have h₂ := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp log_top).const_mul (A:ℝ)
  have h := density_limit.mul (h₁.add h₂)
  simp only [mul_zero,add_zero] at h
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [hh] with n hn
    have hl := log_nonneg (show (1:ℝ) ≤ ((4 * H n : ℕ):ℝ) by exact_mod_cast
      (show 1 ≤ 4 * H n from by have := hn.1; omega))
    unfold density mainScale testScale
    positivity
  filter_upwards [hh,log_top.eventually_gt_atTop 0] with n hn hl
  have hp : 0 < (H n:ℝ) := by exact_mod_cast hn.1
  have ht := log_le_log hp hn.2
  rw [log_pow] at ht
  rw [Nat.cast_mul,Nat.cast_ofNat,log_mul (by norm_num) hp.ne']
  simp only [Function.comp_apply,id_eq]
  rw [mul_assoc, mul_add (log n),mul_div_cancel₀ _ hl.ne']
  have he : log n * ((A:ℝ) * (log (log n) / log n)) = A * log (log n) := by field_simp
  rw [he]
  refine mul_le_mul_of_nonneg_left (by linarith only [ht]) ?_
  unfold density mainScale testScale
  positivity

end RokickiConstant.MarkedMoments.Lag
