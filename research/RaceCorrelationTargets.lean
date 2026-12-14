/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.RamanujanRaceTargets

/-! # The arithmetic main terms in the two correlations -/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace RokickiConstant.MarkedMoments

/-- Complete-period mean of a pair of divisibility indicators at shift h. -/
noncomputable def crtDensity (d e h : ℕ) : ℝ :=
  if d.gcd e ∣ h then 1 / (d.lcm e : ℝ) else 0

/-- Main term for primes in a residue class of a single modulus. -/
noncomputable def reducedDensity (d h : ℕ) : ℝ :=
  if d.Coprime h then 1 / (d.totient : ℝ) else 0

/-- Apply the test sequence to the means F of divisibility indicators. -/
noncomputable def divisorAverage (R B : ℕ) (F : ℕ → ℝ) : ℝ :=
  ∑ r ∈ testModuli R B, ((μ r : ℝ) / r.totient) *
    ∑ d ∈ r.divisors, (d : ℝ) * μ (r/d) * F d

/-- Two distinct divisibility calculations give the same main term. -/
def raceCorrelationLaw : Prop :=
  ∀ R B h,
    divisorAverage R B (fun d ↦ reducedDensity d h) = ramanujanMain R B h ∧
    divisorAverage R B (fun d ↦ divisorAverage R B (fun e ↦ crtDensity d e h)) =
      ramanujanMain R B h

end RokickiConstant.MarkedMoments
