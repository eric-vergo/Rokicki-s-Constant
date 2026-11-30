/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.external.DyadicLeastValuesTargets

/-! # Positive splitting and genuine least sixth-power failures -/

open Filter Erdos980 RokickiConstant.RelativePrimeDensity
open scoped Topology
namespace RokickiConstant.SexticNonresidue

/-- Prime moduli admitting all sixth roots of unity and a sixth root of two. -/
def eligible (P : ℕ) : Prop := P.Prime ∧ P % 6 = 1 ∧ ∃ x : ZMod P, x^6 = 2

/-- All finite unit square and sixth-power tests at distinct odd primes.
The empty tuple is precisely the absolute density 1/12. -/
def positiveSplitting : Prop :=
  ∀ (n : ℕ) (e : Fin n → ℕ), (∀ i, e i ∣ 6) →
    HasDensity Nat.Prime (fun P ↦ eligible P ∧ ∀ i : Fin n, ¬ P ∣ oddPrime i ∧
      ∃ x : ZMod P, x^(e i) = oddPrime i) (1 / (12 * ∏ i, (e i : ℝ)))

/-- The strict event has relative density two fifths on the sextic-eligible
population. Conditioning on it gives the real value D₆. -/
def leastValueBiasLaw : Prop :=
  let strict := fun P ↦ leastKthPowerNonresidue 6 P < leastKthPowerNonresidue 2 P
  HasDensity eligible DyadicNonresidue.classThree Real.rokickiConstant ∧
    HasDensity eligible strict (2/5) ∧
    Tendsto (fun X ↦ (count eligible (fun P ↦ DyadicNonresidue.classThree P ∧ strict P) X : ℝ) /
      count eligible strict X) atTop (𝓝 (CrossBase.distinctFailureBias 6))

end RokickiConstant.SexticNonresidue
