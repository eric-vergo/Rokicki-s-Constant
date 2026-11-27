/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseSignedDyadic
import research.CrossBaseBoundarySlopes
import research.external.CrossBaseRunGrowth
import research.CrossBaseIrrationality
import research.CrossBasePowerSlopes
import research.external.Shiu
import RokickiConstant.General.GeneratingSeries

/-! # Irrational sums and differences for the original prime digits -/

namespace RokickiConstant.External

/-- The sum and difference are irrational at every base `2 ^ k` with `k ≥ 2`. -/
theorem crossBase_unitSlopeIrrationality {k : ℕ} (hk : 2 ≤ k) :
    Irrational (Real.rokickiConstant + Real.rokickiConstantBase (2 ^ k)) ∧
      Irrational (Real.rokickiConstant - Real.rokickiConstantBase (2 ^ k)) :=
  CrossBase.unitSlopeIrrationality_of_runs (consecutivePrimesRuns_four (.inl rfl))
    (consecutivePrimesRuns_four (.inr rfl)) hk

/-- At every inverse power of two below one half, both signed generating-series
combinations with the original binary value are irrational. -/
theorem irrational_sum_and_difference_digitSeries_inv_pow {k : ℕ} (hk : 2 ≤ k) :
    Irrational (Real.rokickiConstant + (digitSeries (((2 : ℂ) ^ k)⁻¹)).re) ∧
      Irrational (Real.rokickiConstant - (digitSeries (((2 : ℂ) ^ k)⁻¹)).re) := by
  have he := digitSeries_inv_natCast (2 ^ k)
  push_cast at he
  rw [he, Complex.ofReal_re]
  exact crossBase_unitSlopeIrrationality hk

/-- Both signs of every power-of-two slope give irrational values for the original
prime generating series at every `2⁻ᵏ` with `k ≥ 2`. -/
theorem irrational_signed_power_mul_digitSeries_inv_pow {k : ℕ} (hk : 2 ≤ k) (v : ℤ) :
    Irrational (Real.rokickiConstant + (2 : ℝ) ^ v * (digitSeries (((2 : ℂ) ^ k)⁻¹)).re) ∧
      Irrational (Real.rokickiConstant - (2 : ℝ) ^ v * (digitSeries (((2 : ℂ) ^ k)⁻¹)).re) := by
  have he := digitSeries_inv_natCast (2 ^ k)
  push_cast at he
  rw [he, Complex.ofReal_re]
  exact CrossBase.primePowerSlopeIrrationality_of_runs (consecutivePrimesRuns_four (.inl rfl))
    (consecutivePrimesRuns_four (.inr rfl)) hk v

/-- Either sign and any power-of-two slope with exponent divisible by `k - 1` are allowed.
In particular every positive or negative exponent is allowed when `k = 2`. -/
theorem crossBase_shiftedSlopeIrrationality {k : ℕ} (hk : 2 ≤ k) {v : ℤ}
    (hv : (↑(k - 1) : ℤ) ∣ v) :
    Irrational (Real.rokickiConstant + (2 : ℝ) ^ v * Real.rokickiConstantBase (2 ^ k)) ∧
      Irrational (Real.rokickiConstant - (2 : ℝ) ^ v * Real.rokickiConstantBase (2 ^ k)) :=
  CrossBase.primeShiftedSlopeIrrationality_of_unit CrossBase.unitSlopeIrrationality_proof
    (consecutivePrimesRuns_four (.inl rfl)) (consecutivePrimesRuns_four (.inr rfl)) hk hv

/-- The sum and difference of the original binary and base-four values are irrational. -/
theorem crossBase_binaryBaseFourIrrationality : CrossBase.binaryBaseFourIrrationality :=
  CrossBase.binaryBaseFourIrrationality_of_runs (consecutivePrimesRuns_four (.inl rfl))
    (consecutivePrimesRuns_four (.inr rfl))

/-- In generating-series notation both real values `ρ ± F(1/4)` are irrational. -/
theorem irrational_sum_and_difference_digitSeries_fourth :
    Irrational (Real.rokickiConstant + (digitSeries (4 : ℂ)⁻¹).re) ∧
      Irrational (Real.rokickiConstant - (digitSeries (4 : ℂ)⁻¹).re) := by
  rw [← show ((4 : ℕ) : ℂ) = 4 by norm_num, digitSeries_inv_natCast, Complex.ofReal_re]
  exact crossBase_binaryBaseFourIrrationality

/-- The full alphabet width gives irrational values of either sign for the prime series. -/
theorem irrational_fullWidth_mul_digitSeries_inv_pow {k : ℕ} (hk : 2 ≤ k) :
    Irrational (Real.rokickiConstant + ((2 : ℝ) ^ k - 1) * (digitSeries (((2 : ℂ) ^ k)⁻¹)).re) ∧
      Irrational (Real.rokickiConstant - ((2 : ℝ) ^ k - 1) * (digitSeries (((2 : ℂ) ^ k)⁻¹)).re) := by
  have he := digitSeries_inv_natCast (2 ^ k)
  push_cast at he
  rw [he, Complex.ofReal_re]
  exact CrossBase.primeFullWidthIrrationality_of_intercept CrossBase.fullWidthDyadicIntercept_proof
    crossBase_positiveDyadicObstruction crossBase_negativeDyadicObstruction
    (consecutivePrimesRuns_four (.inl rfl)) (consecutivePrimesRuns_four (.inr rfl)) hk

/-- The two combinations of the original constant with three times its base-four series
are irrational. -/
theorem irrational_three_mul_digitSeries_fourth :
    Irrational (Real.rokickiConstant + 3 * (digitSeries (4 : ℂ)⁻¹).re) ∧
      Irrational (Real.rokickiConstant - 3 * (digitSeries (4 : ℂ)⁻¹).re) := by
  simpa only [show (2 : ℂ) ^ 2 = 4 by norm_num, show (2 : ℝ) ^ 2 - 1 = 3 by norm_num]
    using irrational_fullWidth_mul_digitSeries_inv_pow (k := 2) (by decide)

/-- For the original odd primes, both signs of every odd integer multiplier yield
irrational combinations with the sparse generating series. -/
theorem irrational_odd_mul_digitSeries_inv_pow {k m : ℕ} (hk : 2 ≤ k) (hm : Odd m) :
    Irrational (Real.rokickiConstant + m * (digitSeries (((2 : ℂ) ^ k)⁻¹)).re) ∧
      Irrational (Real.rokickiConstant - m * (digitSeries (((2 : ℂ) ^ k)⁻¹)).re) := by
  have he := digitSeries_inv_natCast (2 ^ k)
  push_cast at he
  rw [he, Complex.ofReal_re]
  have h := CrossBase.oddSlopeIrrationality_proof Real.rokickiDigit k m hk hm Real.rokickiDigit_le_one
    rokickiDigit_mean_and_zero_runs.2
    (1 / 2) (by norm_num) rokickiDigit_mean_and_zero_runs.1
  simpa only [binaryTail_zero, expansionTail_zero, Real.rokickiConstant, Real.rokickiConstantBase]
    using h

/-- The positive and negative combinations at multiplier five both exceed one full
turn of the signed sparse reading interval. -/
theorem irrational_five_mul_digitSeries_fourth :
    Irrational (Real.rokickiConstant + 5 * (digitSeries (4 : ℂ)⁻¹).re) ∧
      Irrational (Real.rokickiConstant - 5 * (digitSeries (4 : ℂ)⁻¹).re) := by
  simpa only [show (2 : ℂ) ^ 2 = 4 by norm_num, Nat.cast_ofNat]
    using irrational_odd_mul_digitSeries_inv_pow (k := 2) (m := 5) (by decide) (by decide)

/-- For the original prime digit series, both signs of every nonzero dyadic multiplier
are irrational at every sparse power-of-two base. -/
theorem irrational_signed_dyadic_mul_digitSeries_inv_pow {k m : ℕ} (hk : 2 ≤ k) (hm : 0 < m)
    (v : ℤ) :
    Irrational (Real.rokickiConstant + m * (2 : ℝ) ^ v * (digitSeries (((2 : ℂ) ^ k)⁻¹)).re) ∧
      Irrational (Real.rokickiConstant - m * (2 : ℝ) ^ v * (digitSeries (((2 : ℂ) ^ k)⁻¹)).re) := by
  have he := digitSeries_inv_natCast (2 ^ k)
  push_cast at he
  rw [he, Complex.ofReal_re]
  have h := CrossBase.signedDyadicIrrationalityOfMean_proof Real.rokickiDigit k m v hk hm
    Real.rokickiDigit_le_one rokickiDigit_mean_and_zero_runs.2 (1 / 2) (by norm_num)
    rokickiDigit_mean_and_zero_runs.1
  simpa only [binaryTail_zero, expansionTail_zero, Real.rokickiConstant, Real.rokickiConstantBase]
    using h

/-- The signed-dyadic target in integer form, with both prime inputs discharged. -/
theorem crossBase_signedDyadicIrrationality : CrossBase.signedDyadicIrrationality :=
  CrossBase.signedDyadicIrrationality_of_mean (by norm_num : (0 : ℝ) < 1 / 2)
    rokickiDigit_mean_and_zero_runs.1 rokickiDigit_mean_and_zero_runs.2

#print axioms irrational_signed_dyadic_mul_digitSeries_inv_pow
#print axioms crossBase_signedDyadicIrrationality
#print axioms irrational_odd_mul_digitSeries_inv_pow
#print axioms irrational_five_mul_digitSeries_fourth
#print axioms irrational_fullWidth_mul_digitSeries_inv_pow
#print axioms irrational_three_mul_digitSeries_fourth
#print axioms irrational_signed_power_mul_digitSeries_inv_pow
#print axioms crossBase_shiftedSlopeIrrationality
#print axioms crossBase_unitSlopeIrrationality
#print axioms irrational_sum_and_difference_digitSeries_inv_pow
#print axioms crossBase_binaryBaseFourIrrationality
#print axioms irrational_sum_and_difference_digitSeries_fourth

end RokickiConstant.External
