/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude (Anthropic)
-/
import RokickiConstant.General.CoordinateSize
import RokickiConstantPNT.DigitDensity

/-!
# Asymptotic size of the prime-bit coordinates

The prime number theorem gives `π(2 ^ j) ∼ 2 ^ j / (j log 2)`, and then
`π(2 ^ (j + 1)) - π(2 ^ j) ∼ 2 ^ j / (j log 2)`. In particular the dyadic prime counts tend to
infinity, which discharges the hypothesis of the asymptotic statements in
`RokickiConstant.General.CoordinateSize`. For the prime-bit coordinates `ρⱼ` this gives
$$`\rho_j \sim 2^{1 - \pi(2^j)}, \qquad -\frac{j \log \rho_j}{2^j} \to 1,`
and for the Erdős prime series `S` and its `k`-bit sections `Sₖ`,
`S - Sₖ ∼ 2 ^ (k - π(2 ^ k))`.

## Main statements

* `RokickiConstant.PNT.tendsto_primeCounting_two_pow_mul_div`: `π(2 ^ j) j log 2 / 2 ^ j → 1`.
* `RokickiConstant.PNT.tendsto_primeCounting_two_pow_gap_mul_div`:
  `(π(2 ^ (j + 1)) - π(2 ^ j)) j log 2 / 2 ^ j → 1`.
* `RokickiConstant.PNT.tendsto_primeCounting_two_pow_gap_atTop`.
* `RokickiConstant.PNT.tendsto_zpow_mul_primeBitCoordinate`: `2 ^ (π(2 ^ j) - 1) ρⱼ → 1`.
* `RokickiConstant.PNT.tendsto_neg_mul_log_primeBitCoordinate_div`: `-j log ρⱼ / 2 ^ j → 1`.
* `RokickiConstant.PNT.tendsto_primeSeries_sub_bitSection_div`:
  `(S - Sₖ) / 2 ^ (k - π(2 ^ k)) → 1`.

## Tags

prime number theorem, prime-bit coordinates, Erdős prime series
-/

open Filter Finset Real
open scoped Topology

namespace RokickiConstant.PNT

/-- **The prime number theorem at powers of two.** `π(2 ^ j) j log 2 / 2 ^ j → 1`. -/
theorem tendsto_primeCounting_two_pow_mul_div :
    Tendsto (fun j : ℕ ↦ ((2 ^ j : ℕ).primeCounting : ℝ) * j * log 2 / 2 ^ j) atTop (𝓝 1) := by
  have h := (tendsto_classCount_mul_log_div (q := 1) (a := 0) le_rfl (Nat.coprime_zero_left 1 |>.mpr
    rfl) one_pos).comp (tendsto_pow_atTop_atTop_of_one_lt (r := 2) one_lt_two)
  simp only [Nat.totient_one, Nat.cast_one, div_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with j hj
  have hnp : ¬ (2 ^ j).Prime := Nat.Prime.not_prime_pow' (by omega)
  have hc : classCount 1 0 (2 ^ j) = (2 ^ j : ℕ).primeCounting := by
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_succ, Nat.count_eq_card_filter_range,
      classCount]
    simp [hnp, Nat.mod_one]
  simp only [Function.comp_apply, hc]
  push_cast
  rw [Real.log_pow]
  ring

/-- **The dyadic prime counts.** `(π(2 ^ (j + 1)) - π(2 ^ j)) j log 2 / 2 ^ j → 1`. -/
theorem tendsto_primeCounting_two_pow_gap_mul_div :
    Tendsto (fun j : ℕ ↦ (((2 ^ (j + 1) : ℕ).primeCounting - (2 ^ j : ℕ).primeCounting : ℕ) : ℝ)
      * j * log 2 / 2 ^ j) atTop (𝓝 1) := by
  have h := tendsto_primeCounting_two_pow_mul_div
  have h₁ := (h.comp (tendsto_add_atTop_nat 1)).mul (tendsto_natCast_div_add_atTop (1 : ℝ))
  have h₂ := (h₁.const_mul 2).sub h
  norm_num at h₂
  refine h₂.congr fun j ↦ ?_
  have hj : ((j : ℝ) + 1) ≠ 0 := by positivity
  rw [Nat.cast_sub (primeCounting_two_pow_lt_succ j).le]
  simp only [pow_succ]
  field_simp

/-- **The dyadic prime counts tend to infinity.** -/
theorem tendsto_primeCounting_two_pow_gap_atTop :
    Tendsto (fun j : ℕ ↦ (2 ^ (j + 1) : ℕ).primeCounting - (2 ^ j : ℕ).primeCounting)
      atTop atTop := by
  have hlog := Real.log_pos one_lt_two
  have hz : Tendsto (fun j : ℕ ↦ (j : ℝ) * log 2 / 2 ^ j) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa [mul_div_right_comm] using
        (tendsto_pow_const_div_const_pow_of_one_lt 1 one_lt_two).mul_const (log 2)
    · filter_upwards [eventually_ge_atTop 1] with j hj
      have : (0 : ℝ) < j := by exact_mod_cast hj
      exact (show (0 : ℝ) < j * log 2 / 2 ^ j from div_pos (mul_pos this hlog) (by positivity))
  have h := tendsto_primeCounting_two_pow_gap_mul_div.pos_mul_atTop one_pos
    hz.inv_tendsto_nhdsGT_zero
  rw [← tendsto_natCast_atTop_iff (R := ℝ)]
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with j hj
  have : (0 : ℝ) < j := by exact_mod_cast hj
  simp only [Pi.inv_apply]
  field_simp

/-- **Asymptotic size of a coordinate.** `ρⱼ ∼ 2 ^ (1 - π(2 ^ j))`. -/
theorem tendsto_zpow_mul_primeBitCoordinate :
    Tendsto (fun j : ℕ ↦
      (2 : ℝ) ^ (((2 ^ j : ℕ).primeCounting : ℤ) - 1) * primeBitCoordinate j) atTop (𝓝 1) :=
  Real.tendsto_zpow_mul_primeBitCoordinate tendsto_primeCounting_two_pow_gap_atTop

/-- **Logarithmic size of a coordinate.** `-j log ρⱼ / 2 ^ j → 1`. -/
theorem tendsto_neg_mul_log_primeBitCoordinate_div :
    Tendsto (fun j : ℕ ↦ -(j : ℝ) * log (primeBitCoordinate j) / 2 ^ j) atTop (𝓝 1) := by
  have h := tendsto_primeCounting_two_pow_mul_div
  have hz : Tendsto (fun j : ℕ ↦ (j : ℝ) * log 2 / 2 ^ j) atTop (𝓝 0) := by
    simpa [mul_div_right_comm] using
      (tendsto_pow_const_div_const_pow_of_one_lt 1 one_lt_two).mul_const (log 2)
  have hlo := h.sub hz
  rw [sub_zero] at hlo
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo h ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with j hj
    have hl := Real.log_lt_log (primeBitCoordinate_pos j) (primeBitCoordinate_lt_zpow hj)
    rw [Real.log_zpow] at hl
    rw [← sub_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    push_cast at hl
    nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  · filter_upwards [eventually_ge_atTop 1] with j hj
    have hl := Real.log_lt_log (by positivity) (zpow_neg_lt_primeBitCoordinate hj)
    rw [Real.log_zpow] at hl
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    push_cast at hl
    nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]

/-- **The bit-truncation error of the Erdős prime series.** `S - Sₖ ∼ 2 ^ (k - π(2 ^ k))`. -/
theorem tendsto_primeSeries_sub_bitSection_div :
    Tendsto (fun k : ℕ ↦ (ErdosPrimeSeries.primeSeries - ErdosPrimeSeries.bitSection k) /
      (2 : ℝ) ^ ((k : ℤ) - ((2 ^ k : ℕ).primeCounting : ℤ))) atTop (𝓝 1) :=
  ErdosPrimeSeries.tendsto_primeSeries_sub_bitSection_div tendsto_primeCounting_two_pow_gap_atTop

end RokickiConstant.PNT
