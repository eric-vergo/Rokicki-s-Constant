/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PrimeMomentNormality

/-! # Second moments of short races with exact finite support -/

open Real Finset Filter Topology

namespace RokickiConstant.MarkedMoments

open GapWords

/-- +1 on residue one, −1 on residue three. -/
noncomputable def raceSign (m : ℕ) : ℝ := if oddPrime m % 4 = 3 then -1 else 1

/-- Race lead at the right endpoint x. A prime p contributes for p ≤ x < p+H.
Only the first N odd primes are used, including at the boundaries. -/
noncomputable def lead (N H x : ℕ) : ℝ :=
  ∑ m ∈ range N, if x ∈ Ico (oddPrime m) (oddPrime m + H) then raceSign m else 0

/-- The sum includes every translate with nonzero lead. The upper bound
uses the first prime outside the sample. -/
noncomputable def raceEnergy (N H : ℕ) : ℝ :=
  ∑ x ∈ range (oddPrime N + H), lead N H x ^ 2

/-- The total length of overlap of two equal-width strips. -/
noncomputable def overlap (H m n : ℕ) : ℕ := H - (oddPrime n - oddPrime m)

/-- One contribution for each pair m<n. -/
noncomputable def triangularRace (N H : ℕ) : ℝ :=
  ∑ n ∈ range N, ∑ m ∈ range n, raceSign m * raceSign n * overlap H m n

/-- The sharp cutoff includes a prime at distance exactly H. -/
noncomputable def rectangularRace (N H : ℕ) : ℝ :=
  ∑ n ∈ range N, ∑ m ∈ range n,
    if oddPrime n - oddPrime m ≤ H then raceSign m * raceSign n else 0

/-- Two exact finite identities, including the discrete derivative. -/
def raceEnergyLaw : Prop :=
  ∀ N H, raceEnergy N H = H * (N : ℝ) + 2 * triangularRace N H ∧
    raceEnergy N (H + 1) - raceEnergy N H = N + 2 * rectangularRace N H

end RokickiConstant.MarkedMoments
