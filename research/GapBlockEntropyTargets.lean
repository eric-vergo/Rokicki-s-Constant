/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapEntropyTargets

/-! # Shannon entropy of fixed blocks of successive integer prime tails -/

open Finset Filter Real Topology
namespace RokickiConstant.GapCarry
open ErdosTailOrbit

/-- Total information in a finite list of observations, before division by the sample size. -/
noncomputable def sampleCost {α : Type} [DecidableEq α] (I : Finset ℕ) (Y : ℕ → α) : ℝ :=
  ∑ i ∈ I, log ((I.card:ℝ) / (I.filter fun j ↦ Y j = Y i).card)

/-- The entropy cost of a joint observation can be bounded using one common
reference sample, with each component drawn without replacement. -/
def productCostLaw : Prop :=
  ∀ {α β : Type} [DecidableEq α] [DecidableEq β] (m : ℕ) (I J : Finset ℕ)
      (Y : ℕ → α) (X : ℕ → β) (g : Fin m → ℕ → ℕ),
    (∀ r, Set.MapsTo (g r) I J) → (∀ r, Set.InjOn (g r) I) →
    (∀ i ∈ I, ∀ j ∈ I, (∀ r, X (g r i) = X (g r j)) → Y i = Y j) →
    sampleCost I Y ≤ m * sampleCost J X

/-- No wrapping at the end of the sampling shell. -/
noncomputable def tailWord (k i : ℕ) (j : Fin k) := ⌊gapTail (i+j.val)⌋₊

/-- Entropy per fixed block, in units of log log N nats. -/
def blockEntropyLaw : Prop :=
  ∀ k : ℕ, 0 < k → Tendsto (fun N : ℕ ↦
    sampleCost (Ico N (2*N)) (tailWord k) / (N * log (log N))) atTop (𝓝 (k:ℝ))

end RokickiConstant.GapCarry
