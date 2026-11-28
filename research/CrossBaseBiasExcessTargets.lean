/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseBiasOptimalTargets

/-! # Unbounded excess precision for an individual cross-base value -/

open Filter Topology

namespace RokickiConstant.CrossBase

/-- Every fixed additive number of extra bits fails arbitrarily late, for every seed. -/
def biasAdditivePrecisionFails : Prop :=
  ∀ b : ℕ, 3 ≤ b → ∀ S C : ℕ, ∃ᶠ N : ℕ in atTop,
    ¬ biasIsolates b S N ((1/2 : ℝ)^(N+C))

/-- Some fixed finite seed has first-order cost one and unbounded additive excess. -/
def biasUnboundedExcessLaw : Prop :=
  ∀ b : ℕ, 3 ≤ b → ∃ S : ℕ,
    Tendsto (fun N : ℕ ↦ (biasBitCost b S N : ℝ)/N) atTop (𝓝 1) ∧
    ∀ C : ℕ, ∃ᶠ N : ℕ in atTop, N+C < biasBitCost b S N

end RokickiConstant.CrossBase
