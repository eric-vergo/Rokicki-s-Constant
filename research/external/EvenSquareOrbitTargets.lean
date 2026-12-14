/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.external.EvenSquareCantor

/-! # Recovering the prime digits from the frequency of downward bias -/

open Filter Finset Topology
namespace RokickiConstant.EvenSquares

/-- Fractional part after multiplying the complement of twice the frequency by
the product of the first n odd primes. -/
noncomputable def orbit (n : ℕ) : ℝ :=
  Int.fract ((∏ i ∈ range n, (oddPrime i : ℝ)) * (1 - 2 * downward))

/-- The next mixed-radix digit decodes the prime class exactly, and the orbit
is asymptotically split equally between the two endpoints. -/
def orbitLaw : Prop :=
  (∀ n, ⌊(oddPrime n : ℝ) * orbit n⌋ = ((oddPrime n : ℤ) - 1) * Real.rokickiDigit n) ∧
  (∀ n, |orbit n - Real.rokickiDigit n| < (oddPrime n : ℝ)⁻¹) ∧
  ∀ f : ℝ → ℝ, Continuous f →
    Tendsto (fun N : ℕ ↦ (∑ i ∈ range N, f (orbit i)) / N) atTop (𝓝 ((f 0 + f 1) / 2))

end RokickiConstant.EvenSquares
