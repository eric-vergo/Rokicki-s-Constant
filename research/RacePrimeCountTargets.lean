/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.ShellProgressionTargets

/-! # The progression estimate needed for the mixed shifted product -/

open Finset

namespace RokickiConstant.MarkedMoments

/-- Actual primes on the physical interval, without an index convention. -/
def intervalPrimes (Y Z : ℕ) : Finset ℕ := (Ico Y Z).filter Nat.Prime

/-- Unweighted discrepancy from the count on the physical interval divided
by φ(d). Only reduced residue classes enter the hypothesis. -/
def primeDiscrepancy (Y Z d : ℕ) (E : ℝ) : Prop :=
  ∀ a : ℕ, d.Coprime a →
    |(#{i ∈ intervalPrimes Y Z | i ≡ a [MOD d]} : ℝ) -
      (intervalPrimes Y Z).card / (d.totient : ℝ)| ≤ E

/-- The same error controls both orientations up to a possible prime
dividing d and the two ends of the translated interval. -/
def mixedErrorLaw : Prop :=
  ∀ (n Y Z d h : ℕ) (c E : ℝ), 0 < d → oddPrime n ≤ Y → Y ≤ Z →
    Z ≤ oddPrime (2*n) → h ≤ Y → 0 ≤ c → 0 ≤ E → primeDiscrepancy Y Z d E →
    mixedError n Y Z c (c * (intervalPrimes Y Z).card / n) h d ≤
      c * (E + 1 + 2 * (h : ℝ)) / n

end RokickiConstant.MarkedMoments
