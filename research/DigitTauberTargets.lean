/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Exp

/-! # A Tauberian criterion for bounded centered lag products -/

open Filter Topology Finset
namespace RokickiConstant

/-- The coefficient bound is enough to recover unweighted means. -/
def boundedTauberLaw : Prop :=
  ∀ a : ℕ → ℝ, (∀ i, |a i| ≤ 1) →
    Tendsto (fun s : ℝ ↦ (1-s) * ∑' i, a i * s^i) (𝓝[<] 1) (𝓝 0) →
    Tendsto (fun N : ℕ ↦ (∑ i ∈ range N, a i) / (N:ℝ)) atTop (𝓝 0)

end RokickiConstant
