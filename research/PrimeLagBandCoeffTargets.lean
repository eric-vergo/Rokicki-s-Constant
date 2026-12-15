/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagBandClassTargets
import research.PrimeLagTestTargets
import research.PrimeLagBandEuler

/-! # Collecting the capped test by divisibility conditions -/

open Finset Real
namespace RokickiConstant.MarkedMoments.Lag.Band

def support (y : ℕ) :=
  (selections y 20).image (fun s ↦ period (selected (y := y) s))

def moduli (y : ℕ) := (squarefreeRange (y^42)).filter (· ∣ period (allPrimes y))

noncomputable def divWeight (y d : ℕ) := ∑ r ∈ (support y).filter (d ∣ ·), beta r d

/-- The test has a short divisor expansion. Even a heavily repeated divisor
has total coefficient bounded by one copy of the complete Euler product. -/
def divisorExpansion : Prop :=
  ∀ y : ℕ, 2 ≤ y →
    (∀ i : ℕ, test y 20 i = ∑ d ∈ moduli y, divWeight y d * (if d ∣ i then 1 else 0)) ∧
    ∀ d ∈ moduli y, |divWeight y d| ≤ euler (allPrimes y)

def tupleModuli (y k : ℕ) := Fintype.piFinset (fun _ : Fin k ↦ moduli y)

/-- For a fixed lcm, each coordinate can be only one of its positive divisors. -/
def tupleCost : Prop :=
  ∀ y k Q : ℕ, (y^42)^k ≤ Q → ∀ E : ℕ → ℝ, (∀ m, 0 ≤ E m) →
    ∑ d ∈ tupleModuli y k, E (commonModulus d) ≤
      ∑ m ∈ squarefreeRange Q, (divisorsCount m:ℝ)^k * E m

end RokickiConstant.MarkedMoments.Lag.Band
