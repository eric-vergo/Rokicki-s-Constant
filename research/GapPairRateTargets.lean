/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapUnfoldedTargets

/-! # Actual entropy of blocks of two-gap observations -/

open Filter Finset Real Topology
namespace RokickiConstant.GapCarry

/-- The exact k-pair shell has N−2k starts. Its entropy is measured in nats. -/
noncomputable def pairEntropy (N k : ℕ) :=
  sampleCost (Ico N (2*N-2*k)) (pairWord k) / (↑(N-2*k):ℝ)

/-- First-order entropy rate for any fixed number of observed pairs. -/
def pairRateLaw : Prop :=
  ∀ k : ℕ, 0 < k → Tendsto (fun N : ℕ ↦ pairEntropy N k / log (log N)) atTop (𝓝 (k:ℝ))

/-- A strict saving over the geometric bound for even integers of mean 3 log N.
The total information bound is uniform in k, with N rather than N−2k on the right. -/
def pairEntropySaving : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∀ᶠ N : ℕ in atTop, ∀ k : ℕ,
    sampleCost (Ico N (2*N-2*k)) (pairWord k) ≤
      (k:ℝ)*N*(log (log N) + 1 + log (3/2) - η)

end RokickiConstant.GapCarry
