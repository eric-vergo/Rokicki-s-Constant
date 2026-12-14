/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PrimeRaceEnergy

/-! # A twisted divisor test for the short prime race -/

open Finset Filter Topology

namespace RokickiConstant.MarkedMoments

/-- The two divisibility conditions for d and 2d merge on even shifts
when d is odd. The positive shifts considered are 2, 4, ..., 2t. -/
noncomputable def twistedDivisor (d t : ℕ) : ℝ :=
  ∑ j ∈ range t, if d ∣ j + 1 then (-1 : ℝ) ^ (j + 1) else 0

/-- The full triangular average, including both directions of even shifts.
The coefficient at k corresponds to the odd divisor 2k+1. Only k < H
can contribute to nonzero shifts of magnitude less than H. -/
noncomputable def twistedModel (H : ℕ) (D : ℝ) (b : ℕ → ℝ) : ℝ :=
  D + 2 * (∑ t ∈ range H, ∑ k ∈ range H, b k * twistedDivisor (2*k+1) (t/2)) / H

/-- Normalized real part of the mixed product. The test is already
scaled by the density of primes. Its imaginary part pairs with the lead. -/
noncomputable def mixedTest (N H : ℕ) (v : ℕ → ℝ) : ℝ :=
  (∑ x ∈ range (oddPrime N + H), lead N H x * v x) / (H * (N : ℝ))

/-- Both coordinates of the test enter its mean square. -/
noncomputable def squareTest (N H : ℕ) (u v : ℕ → ℝ) : ℝ :=
  (∑ x ∈ range (oddPrime N + H), ((u x)^2 + (v x)^2)) / (H * (N : ℝ))

/-- External estimates required for the transfer at each fixed exponent.
The analytic construction of the tests is in prime-race-lower-bound.md. -/
def raceTestInput (H : ℕ → ℕ) : Prop :=
  ∀ θ : ℝ, 0 < θ → θ < 1 / 2 →
    ∃ (D : ℕ → ℝ) (b u v : ℕ → ℕ → ℝ),
      Tendsto D atTop (𝓝 θ) ∧
      Tendsto (fun N ↦ ∑ k ∈ range (H N), |b N k|) atTop (𝓝 0) ∧
      Tendsto (fun N ↦ mixedTest N (H N) (v N) -
        twistedModel (H N) (D N) (b N)) atTop (𝓝 0) ∧
      Tendsto (fun N ↦ squareTest N (H N) (u N) (v N) -
        twistedModel (H N) (D N) (b N)) atTop (𝓝 0)

/-- Exact alternating count, finite energy comparison, and the half bound
in eventual lower bound form, conditional on the two test estimates. -/
def raceLowerBoundLaw : Prop :=
  (∀ d t, Odd d → twistedDivisor d t = ((-1 : ℝ) ^ (t / d) - 1) / 2) ∧
  (∀ N H u v, 2 * mixedTest N H v - squareTest N H u v ≤
    raceEnergy N H / (H * (N : ℝ))) ∧
  (∀ H, raceTestInput H → ∀ c : ℝ, c < 1 / 2 →
    ∀ᶠ N in atTop, c < raceEnergy N (H N) / (H N * (N : ℝ)))

end RokickiConstant.MarkedMoments
