/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapWordShannonTargets
import research.GapInnovationTargets

/-! # Pooled conditional entropy of observed two-gap innovations -/

open Filter Finset Real
namespace RokickiConstant.GapCarry
open ErdosPrimeSeries

/-- The packet of length two immediately before each of the h+1 labels. -/
noncomputable def foldedInnovations (L h i : ℕ) (j : Fin (h+1)) :=
  innovation j.val i % 2^L

noncomputable def predictiveCost (I : Finset ℕ) (L : ℕ) {α : Type} [DecidableEq α]
    (Y : ℕ → α) : ℝ :=
  sampleCost I (fun i ↦ (pastLabel L (i-2), Y i)) - sampleCost I (fun i ↦ pastLabel L (i-2))

/-- Condition once on the preceding label. No loss for passing to the observed
innovations, and dropping the conditioning can only increase information. -/
def predictiveLaw : Prop :=
  ∀ (L h : ℕ) (I : Finset ℕ), (∀ i ∈ I, L+2 ≤ i) →
    predictiveCost I L (foldedInnovations L h) = predictiveCost I L (signatureWord L 2 h) ∧
    predictiveCost I L (signatureWord L 2 h) ≤ sampleCost I (signatureWord L 2 h)

def predictiveCriterion : Prop :=
  (∀ ε : ℝ, 0 < ε → ∀ H : ℕ, ∃ᶠ N : ℕ in atTop, ∃ L h : ℕ, 2*L ≤ N ∧ H ≤ h ∧
    ∃ I ⊆ Ico N (2*N-2*h), I.Nonempty ∧
      ((h:ℝ)+1)*I.card*(log (N*log N/(2*I.card)) + 1 - ε) ≤
        predictiveCost I L (foldedInnovations L h)) → Irrational primeSeries

end RokickiConstant.GapCarry
