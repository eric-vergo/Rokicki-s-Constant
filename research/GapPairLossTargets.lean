/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapPairRateTargets
import research.GapSampleCost

/-! # Additive information loss for the actual two-gap words -/

open Filter Finset Real
namespace RokickiConstant.GapCarry

/-- A scale-sensitive bound, simultaneous over arbitrary sets of pair words. -/
def pairSmallSetLaw : Prop :=
  ∀ k : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ u : ℝ, 1 ≤ u →
    ∀ S : Finset (Fin k → ℕ), ∀ I ⊆ Ico N (2*N),
      (∀ i ∈ I, pairWord k i ∈ S) →
      (I.card:ℝ) ≤ N/u + S.card * (C*u^(k+2*(2*k+1)^2)*N) / (log N)^k

/-- A bounded additive deficiency for each fixed number of gap pairs. -/
def pairAdditiveLaw : Prop :=
  ∀ k : ℕ, ∃ B : ℝ, 0 < B ∧ ∀ᶠ N : ℕ in atTop,
    k*log (log N) - B ≤ pairEntropy N k

end RokickiConstant.GapCarry
