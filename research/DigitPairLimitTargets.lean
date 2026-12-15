/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.DigitFourierTargets

/-! # Ordinary pair frequencies and radial mode limits -/

open Filter Topology Finset
namespace RokickiConstant

/-- Starts in [0,N), including the d-digit guard beyond the cutoff. -/
def lagProductMean (d : ℕ) (L : ℝ) : Prop :=
  Tendsto (fun N : ℕ ↦ (∑ i ∈ range N, lagDigit d i) / (N:ℝ)) atTop (𝓝 L)

/-- Only positive d have candidate L = 1/4. Frequency zero has L = 1/2. -/
def radialPairLaw : Prop :=
  ∀ d : ℕ, ∀ L : ℝ, 0 ≤ L → L ≤ 1 →
    (lagProductMean d L ↔
      Tendsto (fun r : ℝ ↦ (1-r^2)*(energyMode r d).re) (𝓝[<] 1) (𝓝 L))

end RokickiConstant
