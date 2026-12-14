/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.DivisorBudgetTargets

/-! # An unweighted mean discrepancy input for the short prime race -/

open Finset Filter Topology

namespace RokickiConstant.MarkedMoments

/-- The prime and lattice discrepancies are summed over unweighted, permitted
moduli. Only their combined upper bound needs to vanish after scaling. -/
def meanProgressionInput (H R B Y Z : ℕ → ℕ) (c w : ℕ → ℝ) (θ : ℝ) : Prop :=
  Tendsto (fun n ↦ w n * ramanujanMain (R n) (B n) 0) atTop (𝓝 θ) ∧
  Tendsto (fun n ↦ |w n| * ∑ k ∈ range (H n),
    |foldedWeight (ramanujanWeight (R n) (B n)) k|) atTop (𝓝 0) ∧
  ∃ δ : ℕ → ℝ, Tendsto (fun n ↦ (1 + 2 * (H n : ℝ)) * δ n) atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, ∀ h ≤ H n,
      (ramanujanMain (R n) 1 0)^2 *
        (∑ d ∈ testModuli (R n) (B n), mixedError n (Y n) (Z n) (c n) (w n) h d) ≤ δ n ∧
      (ramanujanMain (R n) 1 0)^4 *
        (∑ d ∈ testModuli (R n) (B n), ∑ e ∈ testModuli (R n) (B n),
          squareError n (Y n) (Z n) (c n) (w n) h d e) ≤ δ n

/-- Transferring ordinary sums of absolute errors to shell energy. -/
def meanProgressionLaw : Prop :=
  ∀ H R B Y Z c w θ, (∀ᶠ n in atTop, 0 < H n) →
    meanProgressionInput H R B Y Z c w θ → ∀ a : ℝ, a < θ →
      ∀ᶠ n in atTop, a < shellEnergy n (H n) / (H n * (n : ℝ))

end RokickiConstant.MarkedMoments
