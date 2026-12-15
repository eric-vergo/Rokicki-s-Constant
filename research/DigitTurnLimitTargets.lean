/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.DigitTurnTargets

/-! # A coefficientwise normality test at each order -/

open Filter Topology Finset
namespace RokickiConstant.Angular

def productMean (a : ℕ → ℝ) (J : Finset ℕ) (L : ℝ) : Prop :=
  Tendsto (fun N : ℕ ↦ (∑ n ∈ range N, ∏ j ∈ J, a (n+j)) / N) atTop (𝓝 L)

def turnLimitLaw : Prop :=
  ∀ (a : ℕ → ℝ), (∀ n, |a n| ≤ 1) → ∀ J : Finset ℕ, 0 ∈ J →
    ∀ L : ℝ, (∀ n : ℕ, |(∏ j ∈ J, a (n+j)) - L| ≤ 1) →
      (Tendsto (productMode (weightedSeries a) J) (𝓝[<] 1) (𝓝 (L:ℂ)) ↔ productMean a J L)

end RokickiConstant.Angular
