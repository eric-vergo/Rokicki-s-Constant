/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagHighPrimeTargets

/-! # Explicit width and retained fraction for the near-linear lag bound -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Band.High

def sized (r B : ℕ) (κ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ A : ℕ, ∀ᶠ n : ℕ in atTop,
    ∀ d : ℕ, 0 < d → (d:ℝ) ≤ (log n)^A →
      let H := ⌈(B:ℝ) * d^2 * log n⌉₊
      let T := windowTest n H (level r n) 20
      0 < H ∧ ((oddPrime (2*n):ℝ) + H) * d^2 ≤ κ * H * n / 2 ∧
        κ * H * n ≤ projection n H T ∧ weightedEven r n H T ≤ C * d^(2*r) * H * (n:ℝ)

def sizedLaw (r : ℕ) : Prop := sized r (112896*r) ((1/(504*(r:ℝ)))/16)

end RokickiConstant.MarkedMoments.Lag.Band.High
