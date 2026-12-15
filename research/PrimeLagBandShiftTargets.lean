/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagBandCovarianceTargets
import research.PrimeLagBandWindowSplit

/-! # Pointwise correlation estimates on the physical shell -/

open Finset Filter Real ArithmeticFunction
open scoped ArithmeticFunction.Moebius
namespace RokickiConstant.MarkedMoments.Lag.Band

/-- Multiplicative normalization uses the density times the actual number of primes. -/
def shiftRate (P : ℕ → ℕ → ℝ) : Prop :=
  ∀ A j : ℕ, ∀ᶠ n : ℕ in atTop, ∀ h : ℕ, (h:ℝ) ≤ (Real.log n)^A →
    |symShift (oddPrime (2*n)) (P n) (scaled n) h - scale n * n * corr (depth n) h| ≤
      n / (Real.log n)^j

/-- The full-length main term includes the two discarded end strips in its error. -/
def latticeBound : Prop :=
  ∀ y Y Z h : ℕ, 2 ≤ y → Y + h ≤ Z →
    |(∑ i ∈ Ico Y (Z-h), test y 20 i * test y 20 (i+h)) -
      (Z - Y : ℕ) * corr y h| ≤
      (y^42:ℝ)^2 * (euler (allPrimes y))^2 * (1 + (h:ℝ))

end RokickiConstant.MarkedMoments.Lag.Band
