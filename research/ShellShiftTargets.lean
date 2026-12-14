/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.RaceProjectionTargets
import research.RaceShellTargets

/-! # Testing the prime-index shell against a Ramanujan sum -/

open Finset Filter Topology ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace RokickiConstant.MarkedMoments

/-- Counting measure of the n odd primes with indices in [n,2n). -/
noncomputable def shellPrimes (n i : ℕ) : ℝ :=
  ∑ j ∈ range n, if i = oddPrime (n + j) then (1 : ℝ) else 0

/-- The divisor test scaled by c, with physical support [Y,Z). -/
noncomputable def divisorTest (R B Y Z : ℕ) (c : ℝ) (i : ℕ) : ℝ :=
  if i ∈ Ico Y Z then
    c * ∑ r ∈ testModuli R B, ((μ r : ℝ) / r.totient) * ramanujan r i
  else 0

/-- Symmetric shifted product with both indices below the first prime
outside the shell. The denominator is the number of primes in the shell. -/
noncomputable def shellShift (n : ℕ) (A B : ℕ → ℝ) (h : ℕ) : ℝ :=
  symShift (oddPrime (2 * n)) A B h / n

/-- Normalized mixed and test-square correlations at visible shifts.
The test scale c and the main coefficient w may differ if the test
uses a proper subinterval. A single fixed level θ suffices. -/
def shellShiftInput (H R B Y Z : ℕ → ℕ) (c w : ℕ → ℝ) (θ : ℝ) : Prop :=
  let L := fun n ↦ divisorTest (R n) (B n) (Y n) (Z n) (c n)
  shiftInput H R B w (fun n ↦ shellShift n (shellPrimes n) (L n)) θ ∧
  shiftInput H R B w (fun n ↦ shellShift n (L n) (L n)) θ

/-- The exact finite normalized inequality and transfer to arbitrary
eventual widths. No estimate about the prime correlations is implicit. -/
def shellShiftLaw : Prop :=
  (∀ n H L, 0 < H →
    2 * shiftProjection H (shellShift n (shellPrimes n) L) -
      shiftProjection H (shellShift n L L) ≤ shellEnergy n H / (H * (n : ℝ))) ∧
  (∀ H R B Y Z c w θ, (∀ᶠ n in atTop, 0 < H n) →
    shellShiftInput H R B Y Z c w θ → ∀ a : ℝ, a < θ →
      ∀ᶠ n in atTop, a < shellEnergy n (H n) / (H n * (n : ℝ)))

end RokickiConstant.MarkedMoments
