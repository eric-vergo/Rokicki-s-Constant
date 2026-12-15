/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapWordNormality

/-! # A single limit of weighted collisions of prime XOR words -/

open Real Finset Filter Topology
namespace RokickiConstant.PrimeXor
open GapWords

/-- A difference in ZMod 2 is an XOR. A word can extend past the Nth anchor. -/
noncomputable def word (m n i r : ℕ) : Word r :=
  fun j ↦ (rokickiDigit (m+i+j) : Bit) - (rokickiDigit (n+i+j) : Bit)

/-- Sampling two shifts independently with replacement retains all diagonal pairs. -/
noncomputable def collision (L m n r : ℕ) : ℝ :=
  (∑ i ∈ range L, ∑ j ∈ range L, if word m n i r = word m n j r then (1:ℝ) else 0) /
    (L:ℝ)^2

/-- The physical gap in units of L, rounded up. -/
noncomputable def band (L m n : ℕ) : ℕ := (oddPrime n - oddPrime m + L - 1) / L

/-- Use all pairs of the first N odd primes and lengths one through the bit length of N. -/
noncomputable def score (N : ℕ) : ℝ :=
  let L := Nat.log 2 N + 1
  (∑ n ∈ range N, ∑ m ∈ range n, (1/2:ℝ)^band L m n *
    ∑ r ∈ Ioc 0 L, (1/2:ℝ)^r * (collision L m n r - (1/2:ℝ)^r)) / N

/-- Binary normality of the original value and one numerical limit. -/
def scoreLaw : Prop :=
  rokickiConstant.IsNormal 2 ↔ Tendsto score atTop (𝓝 0)

end RokickiConstant.PrimeXor
