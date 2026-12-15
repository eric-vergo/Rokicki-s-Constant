/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeTripleTargets

/-! # Uniform second factorial moment and lower tail estimates -/

open Finset Filter Real
namespace RokickiConstant.GapCarry
open ErdosTailOrbit

/-- Ordered pairs of distinct forward primes, for all nonnegative window lengths. -/
def factorialMomentLaw : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ L : ℕ, L ≤ N → ∀ a : ℝ, 0 ≤ a →
    (∑ i ∈ Ico N (2*N), (futureCount (i+L) a : ℝ) * (futureCount (i+L) a - 1 : ℝ)) ≤
      C * N * (a / log N)^2

open Classical in
/-- Count small discounted tails even when the threshold varies with the shell. -/
def smallTailLaw : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ L : ℕ, L ≤ N → ∀ y : ℝ, 0 ≤ y →
    (((Ico N (2*N)).filter fun i ↦ gapTail (i+L) ≤ y).card : ℝ) ≤
      C * N * (y / log N)^2

end RokickiConstant.GapCarry
