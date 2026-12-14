/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.RHThresholdTargets

/-! # Decoding prime-count markers from a square-root short-interval estimate -/

open Filter Real
namespace RokickiConstant.ErdosPrimeSeries

private theorem eventually_sqrt_room :
    ∀ᶠ k : ℕ in atTop, 10 * (k + 4 : ℝ) ≤ Real.sqrt (2 ^ k : ℝ) := by
  have hb : 1 < Real.sqrt 2 := Real.one_lt_sqrt_two
  have h := (isLittleO_coe_const_pow_of_one_lt (R := ℝ) hb).bound
    (show 0 < (1:ℝ)/20 by norm_num)
  filter_upwards [h, eventually_ge_atTop 4] with k hk hk4
  simp only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k),
    abs_of_nonneg (pow_nonneg (Real.sqrt_nonneg _) k)] at hk
  have hs : Real.sqrt (2 ^ k : ℝ) = Real.sqrt 2 ^ k := by
    apply (Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)).mpr
    rw [← mul_pow, Real.mul_self_sqrt (by norm_num)]
  rw [hs]
  have : (4:ℝ) ≤ k := by exact_mod_cast hk4
  change (k:ℝ) ≤ 1/20 * Real.sqrt 2 ^ k at hk
  linarith

/-- Bins with index at most the target contain the square-root/logarithm window. -/
private theorem window_fits {M j : ℕ} (hL : 1 ≤ Real.log M)
    (hroom : 10 * Real.log M ≤ Real.sqrt M)
    (hj : (j : ℝ) ≤ M / (100 * Real.log M ^ 2)) :
    let x := (j + 1) * M
    3 * Real.sqrt x * Real.log x ≤ M := by
  let L := Real.log M
  have hLp : 0 < L := by dsimp [L]; linarith
  have hM : (0 : ℝ) < M := by
    by_contra! hn
    have hz := le_antisymm hn (Nat.cast_nonneg M)
    simp [hz] at hL
    linarith
  have hj' := (le_div_iff₀ (show 0 < 100 * L ^ 2 by positivity)).mp hj
  have hs := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) M)
  have hlarge : 100 * L ^ 2 ≤ M := by
    nlinarith [sq_le_sq' (show -(Real.sqrt M) ≤ 10*L by linarith [Real.sqrt_nonneg (M:ℝ)]) hroom]
  let x := (j + 1) * M
  have hx : (x:ℝ) = (j+1:ℝ) * M := by simp [x]
  have hunit : 1 ≤ L := hL
  have hjM : (j+1:ℝ) ≤ M := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (show 0 ≤ 100 * L^2 - 2 by nlinarith [sq_nonneg (L-1)])]
  have hlog : Real.log x ≤ 2 * L := by
    calc
      _ ≤ Real.log ((M:ℝ)^2) := Real.log_le_log (by rw [hx]; positivity)
        (by rw [hx,pow_two]; exact mul_le_mul_of_nonneg_right hjM hM.le)
      _ = _ := by simp [Real.log_pow,L]
  have hxL : (6 * Real.sqrt x * L)^2 ≤ (M:ℝ)^2 := by
    have hjL : 36 * ((j:ℝ)+1) * L^2 ≤ M := by
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (sq_nonneg L)]
    have hp := mul_le_mul_of_nonneg_right hjL hM.le
    have hsx : Real.sqrt x ^ 2 = ((j:ℝ)+1)*M := (Real.sq_sqrt (Nat.cast_nonneg _)).trans hx
    calc
      _ = 36 * (Real.sqrt x ^ 2) * L^2 := by ring
      _ ≤ _ := by rw [hsx]; nlinarith only [hp]
  have hlin : 6 * Real.sqrt x * L ≤ M := by nlinarith [Nat.cast_nonneg (α := ℝ) M]
  exact (mul_le_mul_of_nonneg_left hlog (show 0 ≤ 3 * Real.sqrt x by positivity)).trans
    (by linarith)

theorem sqrtLogThresholdLaw_of_intervalCount (H : sqrtLogIntervalCount) :
    sqrtLogThresholdLaw := by
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp H
  have ht := tendsto_pow_atTop_atTop_of_one_lt (r := (2:ℕ)) one_lt_two
  have hlog := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp ht))
    (eventually_ge_atTop 1)
  filter_upwards [eventually_sqrt_room, eventually_decodesThrough_of_bin_counts,
    ht (eventually_ge_atTop n₀), hlog] with k hroom hd hbase hL
  let M := 2 ^ k
  have hc : (M:ℝ) = 2 ^ k := by simp [M]
  change 1 ≤ Real.log (M:ℝ) at hL
  rw [← hc] at hroom
  have hlogk : Real.log (M:ℝ) ≤ k := by
    rw [hc,Real.log_pow]
    exact mul_le_of_le_one_right (Nat.cast_nonneg k) (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])
  have hpos : 0 < Real.log (M:ℝ) := by linarith
  have hbound : (sqrtLogMarker k:ℝ) ≤ M / (100 * Real.log M ^ 2) := by
    rw [hc]; exact Nat.floor_le (by positivity)
  have hall (h : ℕ) (hh : h ≤ sqrtLogMarker k) : decodesThrough k h := by
    have hr := (Nat.cast_le (α := ℝ)).mpr hh |>.trans hbound
    have hden : 1 ≤ 100 * Real.log (M:ℝ)^2 := by nlinarith [sq_nonneg (Real.log M - 1)]
    apply hd h
    · exact_mod_cast hr.trans (div_le_self (Nat.cast_nonneg _) hden)
    intro j hj
    let x := (j+1)*M
    have hxM : M ≤ x := Nat.le_mul_of_pos_left _ (by omega)
    have hw := window_fits hL (by linarith : 10 * Real.log M ≤ Real.sqrt M)
      (((Nat.cast_le (α := ℝ)).mpr hj).trans hr)
    have hx : (x:ℝ) + 3 * Real.sqrt x * Real.log x ≤ ((j+2)*M:ℕ) := by
      push_cast; change _ ≤ ((j:ℝ)+2)*M
      have he : (x:ℝ) = ((j:ℝ)+1)*M := by simp [x]
      change 3 * Real.sqrt x * Real.log x ≤ M at hw
      linarith [show ((j:ℝ)+2)*M = (x:ℝ)+M by rw [he]; ring]
    have hp := Nat.monotone_primeCounting (Nat.floor_le_of_le hx)
    have hn := hn₀ x (hbase.trans hxM)
    have hs := Real.sqrt_le_sqrt ((Nat.cast_le (α := ℝ)).mpr hxM)
    have hct : (k+4:ℝ) ≤ ((⌊(x:ℝ)+3*Real.sqrt x*Real.log x⌋₊.primeCounting-x.primeCounting:ℕ):ℝ) := by
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hhct : k+4 ≤ ⌊(x:ℝ)+3*Real.sqrt x*Real.log x⌋₊.primeCounting-x.primeCounting := by exact_mod_cast hct
    exact hhct.trans (Nat.sub_le_sub_right hp _)
  exact ⟨hall, lt_of_not_ge fun he ↦ (decodingHorizon_spec k).1.2 (hall _ he)⟩

/-- A real liminf above one at any admissible constant below three gives the
integer interval estimate and hence the simultaneous horizon. -/
theorem sqrtLogThresholdLaw_of_liminf {c : ℝ} (hc : c ≤ 3)
    (H : 1 < liminf (sqrtLogCountRatio c) atTop) : sqrtLogThresholdLaw := by
  apply sqrtLogThresholdLaw_of_intervalCount
  have hev := eventually_lt_of_lt_liminf H (isBoundedUnder_of_eventually_ge (a := 0)
    (Eventually.of_forall fun x ↦ show 0 ≤ sqrtLogCountRatio c x by
      unfold sqrtLogCountRatio
      positivity))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hev, eventually_ge_atTop 1] with n hn hn1
  have hp : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn1)
  have hlog : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  unfold sqrtLogCountRatio at hn
  rw [Nat.floor_natCast, lt_div_iff₀ hp, one_mul] at hn
  apply hn.trans_le
  exact_mod_cast Nat.sub_le_sub_right (Nat.monotone_primeCounting (Nat.floor_mono
    (add_le_add_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc hp.le) hlog) (n:ℝ)))) _

end RokickiConstant.ErdosPrimeSeries
