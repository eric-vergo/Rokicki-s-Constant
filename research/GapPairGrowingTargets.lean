/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapPairRateTargets

/-! # Uniform entropy along a growing range of actual pair lengths -/

open Filter Real Topology
namespace RokickiConstant.GapCarry

/-- Simultaneous additive bound with a polynomial cost in the number of pairs. -/
def pairUniformLoss : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ k : ℕ, 0 < k → (k:ℝ) ≤ log (log N) →
    k*log (log N) - C*k^6 ≤ pairEntropy N k

/-- A moving number of observations on the actual shell, with no phase labels. -/
def pairGrowingLaw : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ k : ℕ, 0 < k → (k:ℝ)^6 ≤ log (log N) →
    |pairEntropy N k / (k*log (log N)) - 1| ≤ ε

/-- All eventually positive sequences whose fifth powers are little-o of log log N. -/
def pairSequenceLaw : Prop :=
  ∀ k : ℕ → ℕ, (∀ᶠ N : ℕ in atTop, 0 < k N) →
    Tendsto (fun N ↦ (k N:ℝ)^5/log (log N)) atTop (𝓝 0) →
    Tendsto (fun N ↦ pairEntropy N (k N)/(k N*log (log N))) atTop (𝓝 1)

end RokickiConstant.GapCarry
