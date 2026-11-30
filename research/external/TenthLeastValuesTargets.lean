/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.external.DyadicLeastValuesTargets

/-! # Positive splitting and genuine least tenth-power failures -/

open Filter Erdos980 RokickiConstant.RelativePrimeDensity
open scoped Topology
namespace RokickiConstant.TenthNonresidue

/-- Prime moduli admitting all tenth roots of unity and a tenth root of two. -/
def eligible (P : ℕ) : Prop := P.Prime ∧ P % 10 = 1 ∧ ∃ x : ZMod P, x^10 = 2

/-- The second odd prime is five; a test with an even exponent shares its square test
with the eligibility congruence. -/
def correction {n : ℕ} (e : Fin n → ℕ) : ℕ :=
  if h : 1 < n then Nat.gcd (e ⟨1, h⟩) 2 else 1

/-- All finite unit square and tenth-power tests at distinct odd primes.
The empty tuple is precisely the absolute density 1/40. -/
def positiveSplitting : Prop :=
  ∀ (n : ℕ) (e : Fin n → ℕ), (∀ i, e i ∣ 10) →
    HasDensity Nat.Prime (fun P ↦ eligible P ∧ ∀ i : Fin n, ¬ P ∣ oddPrime i ∧
      ∃ x : ZMod P, x^(e i) = oddPrime i)
      ((correction e : ℝ) / (40 * ∏ i, (e i : ℝ)))

/-- The strict event has relative density 22/45 on the tenth-power eligible
population. Conditioning on it uses the exceptional square class of 5. -/
def leastValueBiasLaw : Prop :=
  let strict := fun P ↦ leastKthPowerNonresidue 10 P < leastKthPowerNonresidue 2 P
  HasDensity eligible DyadicNonresidue.classThree (2 * Real.rokickiConstant - 1/2) ∧
    HasDensity eligible strict (22/45) ∧
    Tendsto (fun X ↦ (count eligible (fun P ↦ DyadicNonresidue.classThree P ∧ strict P) X : ℝ) /
      count eligible strict X) atTop
        (𝓝 (45/11 * (Real.rokickiConstant - 5 * Real.rokickiConstantBase 10)))

end RokickiConstant.TenthNonresidue
