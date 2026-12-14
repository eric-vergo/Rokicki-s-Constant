/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.FortyTwoSquaresTargets
import research.external.DyadicLeastValuesTargets

/-! # Independent quadratic signs after removing the repeated test at seven -/

open Erdos980 RokickiConstant.RelativePrimeDensity
namespace RokickiConstant.FortyTwoNonresidue

/-- Every sign assignment on distinct odd primes other than seven is equally likely.
The test at three also supplies the sign at seven. -/
def independentSquareLaw : Prop :=
  ∀ (S : Finset ℕ), (∀ q ∈ S, q.Prime ∧ q ≠ 2 ∧ q ≠ 7) →
    ∀ B : ℕ → Prop, HasDensity eligible (fun P ↦ ∀ q ∈ S, IsSquare (q : ZMod P) ↔ B q)
      ((1 / 2 : ℝ) ^ S.card)

/-- The first two least values, the missing prime and the class-three probability. -/
def leastSquareLaw : Prop :=
  HasDensity eligible (fun P ↦ leastKthPowerNonresidue 2 P = 3) (1 / 2) ∧
  HasDensity eligible (fun P ↦ leastKthPowerNonresidue 2 P = 5) (1 / 4) ∧
  (∀ P, eligible P → leastKthPowerNonresidue 2 P ≠ 7) ∧
  HasDensity eligible DyadicNonresidue.classThree (2 * Real.rokickiConstant - 3 / 4)

end RokickiConstant.FortyTwoNonresidue
