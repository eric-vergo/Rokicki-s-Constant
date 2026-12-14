/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.ShellShiftTargets
import research.RaceCorrelationTargets

/-! # From individual progression errors to the short prime race -/

open Finset Filter Topology ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace RokickiConstant.MarkedMoments

/-- A scaled multiple-of-d indicator restricted to the physical test interval. -/
noncomputable def progressionTest (Y Z : ℕ) (c : ℝ) (d i : ℕ) : ℝ :=
  if i ∈ Ico Y Z ∧ d ∣ i then c else 0

/-- Sum against the absolute values of the coefficients of the divisor expansion. -/
noncomputable def divisorBudget (R B : ℕ) (E : ℕ → ℝ) : ℝ :=
  ∑ r ∈ testModuli R B, |(μ r : ℝ) / r.totient| *
    ∑ d ∈ r.divisors, |(d : ℝ) * μ (r/d)| * E d

/-- Prime count in the two residue classes h and −h, including edge effects.
Primes are counted by shell index and the shifted argument must be in [Y,Z). -/
noncomputable def mixedError (n Y Z : ℕ) (c w : ℝ) (h d : ℕ) : ℝ :=
  |shellShift n (shellPrimes n) (progressionTest Y Z c d) h - w * reducedDensity d h|

/-- Intersection count of two shifted progressions in the physical test interval. -/
noncomputable def squareError (n Y Z : ℕ) (c w : ℝ) (h d e : ℕ) : ℝ :=
  |shellShift n (progressionTest Y Z c d) (progressionTest Y Z c e) h - w * crtDensity d e h|

/-- The analytic estimates needed before summing the signed main terms. -/
def progressionInput (H R B Y Z : ℕ → ℕ) (c w : ℕ → ℝ) (θ : ℝ) : Prop :=
  Tendsto (fun n ↦ w n * ramanujanMain (R n) (B n) 0) atTop (𝓝 θ) ∧
  Tendsto (fun n ↦ |w n| * ∑ k ∈ range (H n),
    |foldedWeight (ramanujanWeight (R n) (B n)) k|) atTop (𝓝 0) ∧
  ∃ δ : ℕ → ℝ, Tendsto (fun n ↦ (1 + 2 * (H n : ℝ)) * δ n) atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, ∀ h ≤ H n,
      divisorBudget (R n) (B n) (mixedError n (Y n) (Z n) (c n) (w n) h) ≤ δ n ∧
      divisorBudget (R n) (B n) (fun d ↦ divisorBudget (R n) (B n)
        (squareError n (Y n) (Z n) (c n) (w n) h d)) ≤ δ n

/-- The explicit arithmetic estimates imply the prime-shell energy lower bound. -/
def shellProgressionLaw : Prop :=
  ∀ H R B Y Z c w θ, (∀ᶠ n in atTop, 0 < H n) →
    progressionInput H R B Y Z c w θ → ∀ a : ℝ, a < θ →
      ∀ᶠ n in atTop, a < shellEnergy n (H n) / (H n * (n : ℝ))

end RokickiConstant.MarkedMoments
