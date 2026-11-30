/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import RokickiConstant.General.ErdosPrimeSeries
import Mathlib.RingTheory.PowerSeries.WellKnown

/-! # Generating series of the successive odd primes -/

open PowerSeries
namespace RokickiConstant.PrimeCoefficient

/-- The unshifted formal series begins 3 + 5X + 7X². -/
noncomputable def series (K : Type*) [Semiring K] : PowerSeries K :=
  mk fun n ↦ (oddPrime n : K)

/-- Subtract the geometric series and divide all coefficients by two integrally. -/
noncomputable def normalized (K : Type*) [Semiring K] : PowerSeries K :=
  mk fun n ↦ ((oddPrime n / 2 : ℕ) : K)

/-- Each odd prime is twice its normalized coefficient plus one. -/
theorem series_eq (K : Type*) [Semiring K] : series K =
    2 * normalized K + mk (fun _ ↦ (1 : K)) := by
  ext n
  rw [two_mul]
  simp only [series, normalized, map_add, coeff_mk]
  have he : oddPrime n = oddPrime n / 2 + oddPrime n / 2 + 1 := by
    rcases oddPrime_mod_four n with h | h <;> omega
  simpa only [Nat.cast_add, Nat.cast_one] using congrArg (fun u : ℕ ↦ (u : K)) he

/-- The integer normalization recovers precisely the original unshifted binary digits. -/
theorem normalized_two : normalized (ZMod 2) = mk (fun n ↦ (Real.rokickiDigit n : ZMod 2)) := by
  ext n
  simp only [normalized, coeff_mk]
  apply (ZMod.natCast_eq_natCast_iff' _ _ _).mpr
  rcases oddPrime_mod_four n with h | h
  · rw [Real.rokickiDigit_eq_zero_iff.mpr h]
    omega
  · rw [Real.rokickiDigit_eq_one_iff.mpr h]
    omega

/-- The literal unshifted generating function at one half is four times the
Erdős mean minus four. -/
theorem eval_half : (∑' n : ℕ, (oddPrime n : ℝ) * (1 / 2 : ℝ) ^ n) =
    4 * (ErdosPrimeSeries.primeSeries - 1) := by
  rw [ErdosPrimeSeries.primeSeries, ErdosPrimeSeries.summable_primeSeries.tsum_eq_zero_add]
  simp only [Nat.nth_prime_zero_eq_two]
  norm_num
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [one_div_pow, ← div_eq_mul_one_div, pow_succ, pow_succ]
  change _ = 4 * ((oddPrime n : ℝ) / _)
  ring

end RokickiConstant.PrimeCoefficient
