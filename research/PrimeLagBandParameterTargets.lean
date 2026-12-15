/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagBandWindowTargets

/-! # Explicit nonzero cutoff, width and projection constant -/

open Finset Filter Real ArithmeticFunction
open scoped ArithmeticFunction.Moebius
namespace RokickiConstant.MarkedMoments.Lag.Band

/-- Physical-window lower bound with a specified constant. -/
def retains (κ : ℝ) : Prop :=
  ∀ A : ℕ, ∀ᶠ n : ℕ in atTop, ∀ H : ℕ, 0 < H →
    (H:ℝ) ≤ (Real.log n)^A → κ * H * n ≤ projection n H (windowTest n H (depth n) 20)

/-- Positive margins for both the transfer and the fourth moment. -/
def works (B : ℕ) (κ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ A : ℕ, ∀ᶠ n : ℕ in atTop,
    ∀ d : ℕ, 0 < d → (d:ℝ) ≤ (Real.log n)^A →
      let H := ⌈(B:ℝ) * d^2 * Real.log n⌉₊
      let T := windowTest n H (depth n) 20
      0 < H ∧ ((oddPrime (2*n):ℝ) + H) * d^2 ≤ κ * H * n / 2 ∧
        κ * H * n ≤ projection n H T ∧ weightedFourth n H T ≤ C * d^4 * H * (n:ℝ)

def parameterLaw : Prop := works 140001 (1/10000)

end RokickiConstant.MarkedMoments.Lag.Band
