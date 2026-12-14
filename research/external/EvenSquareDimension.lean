/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.external.EvenSquareCover

/-! # The sparse carrier has Hausdorff dimension zero -/

open MeasureTheory Metric Filter Topology Finset
open scoped ENNReal NNReal
namespace RokickiConstant.EvenSquares

private theorem pattern_cost (K : ℕ) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ m : ℕ in atTop, (Fintype.card (Pattern K m) : ℝ) *
      (((2 : ℝ)⁻¹ ^ (m ^ 2)) ^ d) ≤ (2 : ℝ)⁻¹ ^ m := by
  let r := (2 : ℝ)⁻¹ ^ d
  have hr : 0 ≤ r := by unfold r; positivity
  have h1 : r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hd
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one (2 * (2 * K)) hr h1).const_mul
    ((5 : ℝ) ^ (2 * K))
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 2⁻¹)),
    eventually_ge_atTop 1] with m hm hm1
  have hp : 1 ≤ (m : ℝ) := by exact_mod_cast hm1
  have hb : (2 * (m : ℝ)) ^ 2 + 1 ≤ 5 * (m : ℝ) ^ 2 := by nlinarith
  have hc : ((2 * (m : ℝ)) ^ 2 + 1) ^ (2 * K) * r ^ m ≤ 2⁻¹ := by
    refine le_trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hb _) (pow_nonneg hr m)) ?_
    rw [mul_pow, mul_assoc, ← pow_mul]
    exact hm.le
  have he : (((2 : ℝ)⁻¹ ^ (m ^ 2)) ^ d) = (r ^ m) ^ m := by
    rw [← Real.rpow_natCast_mul (by positivity), mul_comm, Real.rpow_mul_natCast
      (by positivity), sq, pow_mul]
  rw [he, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow,
    Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, pow_mul,
    ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) hc _

private theorem patch_cost (K : ℕ) {d : ℝ} (hd : 0 < d) :
    Tendsto (fun m : ℕ ↦ ∑ c, ediam (patch K m c) ^ d) atTop (𝓝 0) := by
  have ht := ENNReal.tendsto_ofReal (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num))
  rw [ENNReal.ofReal_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [eventually_ge_atTop K, pattern_cost K hd] with m hm hc
  refine le_trans (sum_le_sum fun c _ ↦ ENNReal.rpow_le_rpow (patch_diam hm c) hd.le) ?_
  rw [sum_const, card_univ, nsmul_eq_mul, ENNReal.ofReal_rpow_of_nonneg
    (by positivity) hd.le, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hc

theorem carrier_dimension : dimH carrier = 0 := by
  rw [carrier, dimH_iUnion]
  refine le_antisymm (iSup_le fun K ↦ dimH_le fun d hd ↦ ?_) (zero_le)
  by_cases h : d = 0
  · simp [h]
  have hp : 0 < (d : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr h)
  have hu : Tendsto (fun m : ℕ ↦ m ^ 2) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_self_pow (by decide : 2 ≠ 0) n) tendsto_id
  have ht := ENNReal.tendsto_ofReal ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)).comp hu)
  rw [ENNReal.ofReal_zero] at ht
  have he := Measure.hausdorffMeasure_le_liminf_sum (d : ℝ) (readStream '' boundedCharge K)
    _ ht (patch K) ((eventually_ge_atTop K).mono fun _ hm ↦ patch_diam hm)
    (Eventually.of_forall (patch_cover K))
  rw [hd, (patch_cost K hp).liminf_eq] at he
  exact (not_le_of_gt ENNReal.zero_lt_top he).elim

end RokickiConstant.EvenSquares
