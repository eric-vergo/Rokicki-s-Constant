/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagPowerTargets

/-! # Lower density at a fixed positive lag with a near-quadratic loss -/

open Finset Filter Real
namespace RokickiConstant.MarkedMoments

/-- Both zero-based odd-prime indices lie below N. The positive constant
depends only on ε, while the threshold for N may depend on d and ε. -/
def fixedLagPowerLaw : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ d : ℕ, 0 < d →
    ∀ᶠ N : ℕ in atTop, ∀ a : ℕ, a ≤ 1 →
      c * N ≤ (d : ℝ)^(2+ε) *
        (#{i ∈ range (N-d) | rokickiDigit i = a ∧ rokickiDigit (i+d) = a} : ℝ)

end RokickiConstant.MarkedMoments
