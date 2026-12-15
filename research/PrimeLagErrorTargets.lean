/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagMainTargets
import research.PrimeLagScale

/-! # Repeated pair moduli in the weighted progression errors -/

open Finset Real Filter Topology
namespace RokickiConstant.MarkedMoments.Lag

/-- The ordinary number of positive divisors. -/
def divisorsCount (m : ℕ) := m.divisors.card

/-- Harmonic average of any fixed power of the number of divisors. -/
def divisorPowerLaw : Prop :=
  ∀ k X : ℕ, ∑ m ∈ Ioc 0 X, (divisorsCount m:ℝ)^k / m ≤ (1 + log X)^(2^k)

/-- A prime discrepancy bound with one weight for each divisibility test.
Only the squarefree moduli occur after expanding the two Ramanujan sums. -/
def weightedErrorLaw : Prop :=
  ∃ W : ℕ → ℝ, (∀ᶠ n in atTop, ∃ E : ℕ → ℝ, (∀ m, 0 ≤ E m) ∧
      (∀ m ∈ squarefreeRange (cutoff n), primeDiscrepancy (oddPrime n) (oddPrime (2*n)) m (E m)) ∧
      ∑ m ∈ squarefreeRange (cutoff n), (divisorsCount m:ℝ)^2 * E m ≤ W n) ∧
    ∀ k : ℕ, Tendsto (fun n : ℕ ↦ (log n)^k * W n / n) atTop (𝓝 0)

/-- Charging a nonnegative cost once for every pair of divisors of its lcm suffices. -/
def pairCostLaw : Prop :=
  ∀ R Q : ℕ, R^2 ≤ Q → ∀ E : ℕ → ℝ, (∀ m, 0 ≤ E m) →
    ∑ d ∈ squarefreeRange R, ∑ e ∈ squarefreeRange R, E (d.lcm e) ≤
      ∑ m ∈ squarefreeRange Q, (divisorsCount m:ℝ)^2 * E m

end RokickiConstant.MarkedMoments.Lag
