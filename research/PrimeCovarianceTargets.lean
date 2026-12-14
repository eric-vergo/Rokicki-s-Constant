/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PrimeWindowTargets

/-! # Counting two shifted residue tests in a fixed range -/

open Finset
namespace RokickiConstant.MarkedMoments

/-- Complete-period average for a pair of prime tests with offsets below both primes. -/
noncomputable def probeCovariance (q r i j : ℕ) : ℝ :=
  if q = r then
    if i = j then 1 / (q - 1 : ℝ) else -(1 / (q - 1 : ℝ)^2)
  else 0

/-- Only one endpoint error is needed for each of three residue counts. -/
def probeCovarianceLaw : Prop :=
  ∀ Z q r i j : ℕ, q.Prime → r.Prime → i < q → j < r →
    |∑ x ∈ range Z, primeWeight q (x+i) * primeWeight r (x+j) -
      (Z : ℝ) * probeCovariance q r i j| ≤ 8

end RokickiConstant.MarkedMoments
