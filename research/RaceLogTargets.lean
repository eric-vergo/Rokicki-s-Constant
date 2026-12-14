/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.RaceBVTargets

/-! # A shell criterion with logarithmic scales and ordinary progression errors -/

open Filter Topology

namespace RokickiConstant.MarkedMoments

/-- Explicit upper bound independent of all Ramanujan coefficients. -/
noncomputable def logErrorCost (n H R : ℕ) (V : ℝ) : ℝ :=
  let L := Real.exp 2 * (1 + Real.log R)
  (1 + 2 * (H : ℝ)) * (L^2 * ((V + R * (1 + 2 * (H : ℝ))) / n) +
    L^4 * ((R : ℝ)^2 * ((1 + (H : ℝ)) / n)))

/-- For B = 1 the reciprocal of B − 1 is zero in Lean. The reciprocal
condition lets exceptional primes escape without restricting how often they occur. -/
def raceLogInput (H R B Y Z : ℕ → ℕ) (V : ℕ → ℝ) (θ : ℝ) : Prop :=
  (∀ᶠ n in atTop, 0 < H n ∧ H n ≤ Y n ∧ oddPrime n ≤ Y n ∧
    Y n + H n ≤ Z n ∧ Z n ≤ oddPrime (2*n) ∧ primeMeanError (R n) (B n) (Y n) (Z n) (V n) ∧
    0 < R n ∧ (B n = 1 ∨ Nat.Prime (B n))) ∧
  Tendsto (fun n ↦ ((B n : ℝ) - 1)⁻¹) atTop (𝓝 0) ∧
  Tendsto (fun n ↦ mainScale n (Y n) (Z n) * Real.log (R n)) atTop (𝓝 θ) ∧
  Tendsto (fun n ↦ mainScale n (Y n) (Z n) *
    (1 + Real.log ((4 * H n : ℕ) : ℝ))) atTop (𝓝 0) ∧
  Tendsto (fun n ↦ logErrorCost n (H n) (R n) (V n)) atTop (𝓝 0)

/-- Arbitrarily close approach to the logarithmic cutoff exponent from below. -/
def raceLogLaw : Prop :=
  ∀ H R B Y Z V θ, raceLogInput H R B Y Z V θ →
    (∃ r, (∀ n, r n ≤ R n) ∧ raceBVInput H r B Y Z V θ) ∧
    ∀ a : ℝ, a < θ → ∀ᶠ n in atTop, a < shellEnergy n (H n) / (H n * (n : ℝ))

end RokickiConstant.MarkedMoments
