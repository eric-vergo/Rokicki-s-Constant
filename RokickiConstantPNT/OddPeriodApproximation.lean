/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude (Anthropic), OpenAI Codex
-/
import RokickiConstantPNT.Errors
import RokickiConstant.General.Decoding
import RokickiConstant.General.OddPeriodApproximation

/-!
# Approximation of Rokicki's constant by fractions `a / (q * 2 ^ N)`

Let `q` divide `2 ^ m - 1` for an odd `m`, for instance `q = 7` with `m = 3`. The fractional
parts `Int.fract (2 ^ n * ρ)` are the normalized truncation errors of `ρ`, and their Cesàro mean
is `1 / 2` unconditionally. The general theorem on odd-period grids then shows that the grid
`ℤ / (q * 2 ^ N)` approximates `ρ` no better than to exponent `1`.

## Main statements

* `RokickiConstant.PNT.tendsto_fract_two_pow_mul_rokickiConstant_mean`: the doubling orbit of
  `ρ` has Cesàro mean `1 / 2`.
* `RokickiConstant.PNT.eventually_lt_abs_rokickiConstant_sub_div_mul_two_pow`: for every
  `ε > 0` and all large `N`, every `a / (q * 2 ^ N)` misses `ρ` by more than
  `2 ^ (-(1 + ε) N)`.
* `RokickiConstant.PNT.tendsto_abs_rokickiConstant_sub_round_div_mul_two_pow_rpow_inv`: the
  `N`-th root of the distance from `ρ` to the nearest point of `ℤ / (q * 2 ^ N)` tends to `1 / 2`.
* `RokickiConstant.PNT.eventually_lt_abs_rokickiConstant_sub_div_seven_mul_two_pow`: the first
  grid that is not dyadic, `q = 7`.
-/

set_option doc.verso true
set_option doc.verso.suggestions false

open Filter Finset Real Topology

namespace RokickiConstant.PNT

/-- The doubling orbit `Int.fract (2 ^ n * ρ)` has Cesàro mean `1 / 2`. -/
theorem tendsto_fract_two_pow_mul_rokickiConstant_mean :
    Tendsto (fun N : ℕ ↦ (∑ n ∈ range N, Int.fract (2 ^ n * rokickiConstant)) / N) atTop
      (𝓝 (1 / 2)) := by
  simp only [fract_two_pow_mul_rokickiConstant]
  exact tendsto_sum_binaryTail_rokickiDigit_div tendsto_rokickiDigit_mean

/-- **Odd-period grids approximate `ρ` to exponent one.** Let `q` divide `2 ^ m - 1` for an odd
`m`. For every `ε > 0` and all large `N`, every `a / (q * 2 ^ N)` misses `ρ` by more than
`2 ^ (-(1 + ε) N)`. -/
theorem eventually_lt_abs_rokickiConstant_sub_div_mul_two_pow {q m : ℕ} (hm : Odd m)
    (hq : q ∣ 2 ^ m - 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ a : ℤ,
      (1 / 2 : ℝ) ^ ((1 + ε) * N) < |rokickiConstant - a / (q * 2 ^ N)| :=
  eventually_lt_abs_sub_div_mul_two_pow tendsto_fract_two_pow_mul_rokickiConstant_mean hm hq hε

/-- **Distance from `ρ` to an odd-period grid.** Let `q` divide `2 ^ m - 1` for an odd `m`. The
`N`-th root of the distance from `ρ` to the nearest point of `ℤ / (q * 2 ^ N)` tends to `1 / 2`. -/
theorem tendsto_abs_rokickiConstant_sub_round_div_mul_two_pow_rpow_inv {q m : ℕ} (hm : Odd m)
    (hq : q ∣ 2 ^ m - 1) :
    Tendsto (fun N : ℕ ↦
      |rokickiConstant - round (q * 2 ^ N * rokickiConstant) / (q * 2 ^ N)| ^ ((N : ℝ)⁻¹))
      atTop (𝓝 (1 / 2)) :=
  tendsto_abs_sub_round_div_mul_two_pow_rpow_inv tendsto_fract_two_pow_mul_rokickiConstant_mean
    hm hq

/-- **The grid `ℤ / (7 * 2 ^ N)`.** For every `ε > 0` and all large `N`, every `a / (7 * 2 ^ N)`
misses `ρ` by more than `2 ^ (-(1 + ε) N)`. -/
theorem eventually_lt_abs_rokickiConstant_sub_div_seven_mul_two_pow {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ a : ℤ,
      (1 / 2 : ℝ) ^ ((1 + ε) * N) < |rokickiConstant - a / (7 * 2 ^ N)| := by
  simpa using eventually_lt_abs_rokickiConstant_sub_div_mul_two_pow (q := 7) (m := 3)
    (by decide) (by decide) hε

end RokickiConstant.PNT
