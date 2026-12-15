/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapPairRateTargets

/-! # Uniform entropy along a growing range of actual pair lengths -/

open Filter Real
namespace RokickiConstant.GapCarry

/-- Simultaneous additive bound with a polynomial cost in the number of pairs. -/
def pairUniformLoss : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ k : ℕ, 0 < k → (k:ℝ) ≤ log (log N) →
    k*log (log N) - C*k^6 ≤ pairEntropy N k

/-- A moving number of observations on the actual shell, with no phase labels. -/
def pairGrowingLaw : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ k : ℕ, 0 < k → (k:ℝ)^6 ≤ log (log N) →
    |pairEntropy N k / (k*log (log N)) - 1| ≤ ε

end RokickiConstant.GapCarry
