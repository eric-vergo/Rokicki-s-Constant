/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseErrorCurveTargets

/-! # Recovering the prime residues from the error-mixture power series -/

open Real

namespace RokickiConstant.CrossBase

private noncomputable def tailSeries (j : ℕ) (z : ℂ) : ℂ :=
  ∑' n, (truncationTail (n+j) : ℂ) * z ^ n

private theorem tail_summable (j : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun n ↦ (truncationTail (n+j) : ℂ) * z ^ n) := by
  apply Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg _) hz)
  intro n
  have h := binaryTail_rokickiDigit_mem_Ioo (n+j)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h.1.le]
  exact mul_le_of_le_one_left (by positivity) h.2.le

private theorem tail_series_step (j : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    tailSeries j z = truncationTail j + z * tailSeries (j+1) z := by
  rw [tailSeries, (tail_summable j hz).tsum_eq_zero_add]
  simp only [Nat.zero_add, pow_zero, mul_one]
  congr 1
  rw [tailSeries, ← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [show n+1+j=n+(j+1) by omega, pow_succ]
  ring

/-- The differences of successive binary tails give exactly the power series of the mixture. -/
theorem hasSum_errorBiasCoeff {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n ↦ (errorBiasCoeff n : ℂ) * z^n) (errorBiasCurve z) := by
  have h := ((tail_summable 2 hz).hasSum.sub (tail_summable 1 hz).hasSum).mul_left z
  rw [← hasSum_nat_add_iff' 1]
  have he : errorBiasCurve z - ∑ i ∈ Finset.range 1, (errorBiasCoeff i : ℂ) * z^i =
      z * (tailSeries 2 z - tailSeries 1 z) := by
    simp only [Finset.sum_range_one, pow_zero, mul_one, errorBiasCoeff]
    change (1-z)*tailSeries 1 z - (truncationTail 1 : ℂ) = _
    linear_combination tail_series_step 1 hz
  rw [he]
  apply h.congr_fun
  intro n
  simp only [errorBiasCoeff, Complex.ofReal_sub, pow_succ]
  ring

/-- The generating identity holds throughout the open disk, including the removable
point at one half in its rational rearrangement. -/
theorem errorBiasCurve_identity {z : ℂ} (hz : ‖z‖ < 1) :
    z * (1 - 2*z) * errorBiasCurve z = (1-z) * (2*(rokickiConstant : ℂ)*z-digitSeries z) := by
  have h : digitSeries z = z * (2 * tailSeries 0 z - tailSeries 1 z) := by
    rw [digitSeries, tailSeries, tailSeries, ← tsum_mul_left,
      ← Summable.tsum_sub ((tail_summable 0 hz).mul_left 2) (tail_summable 1 hz), ← tsum_mul_left]
    apply tsum_congr
    intro n
    have ht : (truncationTail (n+1) : ℂ) =
        2 * (truncationTail n : ℂ) - (rokickiDigit n : ℂ) := by
      exact_mod_cast binaryTail_succ rokickiDigit_le_one n
    rw [Nat.add_zero, ht, pow_succ]; ring
  have hh := tail_series_step 0 hz
  change tailSeries 0 z = (truncationTail 0 : ℂ) + z * tailSeries 1 z at hh
  rw [show truncationTail 0 = rokickiConstant from binaryTail_zero] at hh
  rw [h, hh]
  change _ * ((1-z)*tailSeries 1 z) = _
  ring

/-- Every nonconstant Taylor coefficient has the sign of the residue digit with the
same zero-based index, negative for residue three and positive for residue one. -/
theorem errorBiasCoeff_neg_iff (n : ℕ) :
    errorBiasCoeff (n+1) < 0 ↔ oddPrime (n+1) % 4 = 3 := by
  have h := binaryTail_rokickiDigit_mem_Ioo (n+1)
  change binaryTail rokickiDigit (n+1+1) - binaryTail rokickiDigit (n+1) < 0 ↔ _
  rw [binaryTail_succ rokickiDigit_le_one (n+1)]
  by_cases he : oddPrime (n+1) % 4 = 3
  · have hd : rokickiDigit (n+1) = 1 := by change (if oddPrime _ % 4 = 3 then 1 else 0) = _; simp [he]
    simp only [hd, Nat.cast_one, he, iff_true]
    linarith [h.2]
  · have hd : rokickiDigit (n+1) = 0 := by change (if oddPrime _ % 4 = 3 then 1 else 0) = _; simp [he]
    simp only [hd, Nat.cast_zero, sub_zero, he, iff_false, not_lt]
    linarith [h.1]

/-- Even at one half the error mixture is analytic. -/
theorem analyticAt_errorBiasCurve {z : ℂ} (hz : ‖z‖ < 1) : AnalyticAt ℂ errorBiasCurve z := by
  let r := (‖z‖+1)/2
  have hr : r < 1 := by dsimp [r]; linarith
  have hzr : ‖z‖ < r := by dsimp [r]; linarith
  have hd : DifferentiableOn ℂ (tailSeries 1) (Metric.ball 0 r) := by
    apply Complex.differentiableOn_tsum_of_summable_norm (u := fun k ↦ r^k)
      (summable_geometric_of_lt_one (by positivity) hr)
      (fun k ↦ ((differentiable_pow k).const_mul _).differentiableOn) Metric.isOpen_ball
    intro k w hw
    have he := binaryTail_rokickiDigit_mem_Ioo (k+1)
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg he.1.le]
    apply (mul_le_of_le_one_left (by positivity) he.2.le).trans
    exact pow_le_pow_left₀ (norm_nonneg _) (by simpa using (show dist w 0 ≤ r from hw.le)) _
  exact (analyticAt_const.sub analyticAt_id).mul
    (hd.analyticAt (Metric.isOpen_ball.mem_nhds (by simpa using hzr)))

/-- The uniform coefficient bound gives a geometric enclosure at any radius below one. -/
theorem abs_errorBiasCoeff_lt_one (n : ℕ) : |errorBiasCoeff n| < 1 := by
  cases n with
  | zero => exact (abs_of_pos (binaryTail_rokickiDigit_mem_Ioo 1).1).symm ▸
      (binaryTail_rokickiDigit_mem_Ioo 1).2
  | succ n =>
    change |truncationTail (n+2) - truncationTail (n+1)| < 1
    apply abs_lt.mpr
    have h := binaryTail_rokickiDigit_mem_Ioo (n+1)
    have h' := binaryTail_rokickiDigit_mem_Ioo (n+2)
    exact ⟨by linarith [h'.1,h.2], by linarith [h'.2,h.1]⟩

/-- Uniform geometric remainder after taking the first N Taylor coefficients. -/
theorem norm_errorBiasCurve_sub_prefix_le {z : ℂ} (hz : ‖z‖ < 1) (N : ℕ) :
    ‖errorBiasCurve z - ∑ j ∈ Finset.range N, (errorBiasCoeff j : ℂ) * z^j‖ ≤
      ‖z‖^N / (1-‖z‖) := by
  let f (j : ℕ) := (errorBiasCoeff j : ℂ) * z^j
  have hs : HasSum f (errorBiasCurve z) := hasSum_errorBiasCoeff hz
  have ht := hs.summable.sum_add_tsum_nat_add N
  rw [hs.tsum_eq] at ht
  have he : errorBiasCurve z - ∑ j ∈ Finset.range N, f j = ∑' j, f (j+N) := by
    rw [← ht]; ring
  change ‖errorBiasCurve z - ∑ j ∈ Finset.range N, f j‖ ≤ _
  rw [he]
  have hg := (hasSum_geometric_of_lt_one (norm_nonneg z) hz).mul_right (‖z‖^N)
  apply (norm_tsum_le_tsum_norm ((summable_nat_add_iff N).2 hs.summable).norm).trans
  have hle (j : ℕ) : ‖f (j+N)‖ ≤ ‖z‖^j * ‖z‖^N := by
    dsimp [f]
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, ← pow_add]
    exact mul_le_of_le_one_left (by positivity) (abs_errorBiasCoeff_lt_one _).le
  simpa [hg.tsum_eq, div_eq_inv_mul] using
    (((summable_nat_add_iff N).2 hs.summable).norm.tsum_le_tsum hle hg.summable)

/-- The series, its reciprocal-integer evaluations and its prime sign decoder. -/
theorem errorBiasCurveLaw_proof : errorBiasCurveLaw := by
  refine ⟨fun z hz ↦ ⟨hasSum_errorBiasCoeff hz, errorBiasCurve_identity hz⟩, ?_, errorBiasCoeff_neg_iff⟩
  intro b hb
  have hb' : (3 : ℝ) ≤ b := by exact_mod_cast hb
  have hb₀ : (b : ℂ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  have hz : ‖(b : ℂ)⁻¹‖ < 1 := by
    rw [norm_inv, Complex.norm_natCast]; exact inv_lt_one_of_one_lt₀ (by linarith)
  have h := errorBiasCurve_identity hz
  rw [digitSeries_inv_natCast] at h
  have hb₂ : (b : ℂ) - 2 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : b ≠ 2))
  unfold distinctFailureBias
  push_cast
  field_simp [hb₀, hb₂] at h ⊢
  linear_combination h

end RokickiConstant.CrossBase
