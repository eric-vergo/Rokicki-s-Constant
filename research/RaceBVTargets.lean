/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.RacePrimeCountTargets
import research.MeanProgressionTargets

/-! # Prime-shell energy from a Bombieri–Vinogradov type input -/

open Finset Filter Topology

namespace RokickiConstant.MarkedMoments

/-- Prime density on a half-open physical interval. -/
noncomputable def testScale (Y Z : ℕ) : ℝ :=
  (intervalPrimes Y Z).card / ((Z - Y : ℕ) : ℝ)

/-- The physical interval need not exhaust the index shell. -/
noncomputable def mainScale (n Y Z : ℕ) : ℝ :=
  testScale Y Z * (intervalPrimes Y Z).card / n

/-- Ordinary, unweighted discrepancies in reduced classes on [Y,Z), summed
over moduli through R coprime to B. No principal-term asymptotic is used. -/
def primeMeanError (R B Y Z : ℕ) (V : ℝ) : Prop :=
  ∃ E : ℕ → ℝ, (∀ d, 0 ≤ E d) ∧
    (∀ d ∈ testModuli R B, primeDiscrepancy Y Z d (E d)) ∧
    ∑ d ∈ testModuli R B, E d ≤ V

/-- Total cost of progression discrepancies and the two interval boundaries. -/
noncomputable def primeErrorCost (n H R Y Z : ℕ) (V : ℝ) : ℝ :=
  let c := testScale Y Z
  let G := ramanujanMain R 1 0
  G^2 * (c * (V + R * (1 + 2 * (H : ℝ))) / n) +
    G^4 * ((R : ℝ)^2 * (c^2 * (1 + H) / n))

/-- Beyond the ordinary prime arithmetic progression bound, only scale
limits and containment of the physical test interval are assumed. -/
def raceBVInput (H R B Y Z : ℕ → ℕ) (V : ℕ → ℝ) (θ : ℝ) : Prop :=
  (∀ᶠ n in atTop, 0 < H n ∧ H n ≤ Y n ∧ oddPrime n ≤ Y n ∧
    Y n + H n ≤ Z n ∧ Z n ≤ oddPrime (2*n) ∧ primeMeanError (R n) (B n) (Y n) (Z n) (V n)) ∧
  Tendsto (fun n ↦ mainScale n (Y n) (Z n) * ramanujanMain (R n) (B n) 0) atTop (𝓝 θ) ∧
  Tendsto (fun n ↦ |mainScale n (Y n) (Z n)| * ∑ k ∈ range (H n),
    |foldedWeight (ramanujanWeight (R n) (B n)) k|) atTop (𝓝 0) ∧
  Tendsto (fun n ↦ (1 + 2 * (H n : ℝ)) *
    primeErrorCost n (H n) (R n) (Y n) (Z n) (V n)) atTop (𝓝 0)

/-- No hypothesis on correlations of two primes enters the energy bound. -/
def raceBVLaw : Prop :=
  ∀ H R B Y Z V θ, raceBVInput H R B Y Z V θ → ∀ a : ℝ, a < θ →
    ∀ᶠ n in atTop, a < shellEnergy n (H n) / (H n * (n : ℝ))

end RokickiConstant.MarkedMoments
