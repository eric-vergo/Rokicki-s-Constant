/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagCarryTargets

/-! # Testing rational approximations to the original reading -/

open Filter Real
namespace RokickiConstant.MarkedMoments.Lag.Add

/-- Test the ordinary binary expansion of the shifted rational, including at dyadics. -/
def rationalLaw : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ A : ℝ, 0 ≤ A → ∀ᶠ n : ℕ in atTop,
    ∀ d : ℕ, 0 < d → (d:ℝ) ≤ (log n)^A →
      ∀ (u : ℤ) (D : ℕ), 2^(4*n) * (2^d + 1) ≤ D^2 →
        |rokickiConstant - u / (D:ℝ)| ≤ 1 / (D:ℝ)^2 →
          ∀ a : ℕ, a ≤ 1 →
            c * n ≤ (d:ℝ)^(1+ε) * occurrences ((2^d+1) * (u / (D:ℝ))) n a

end RokickiConstant.MarkedMoments.Lag.Add
