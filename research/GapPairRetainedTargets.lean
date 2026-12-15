/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapPairRateTargets

/-! # Necessary bounds on retained pair samples -/

open Filter Finset Real
namespace RokickiConstant.GapCarry

/-- Strict geometric saving uniform over both length and arbitrary retained starts. -/
def pairRetainedLaw : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∀ᶠ N : ℕ in atTop, ∀ k : ℕ, ∀ I ⊆ Ico N (2*N-2*k),
    I.Nonempty → sampleCost I (pairWord k) ≤
      k*(I.card:ℝ)*(log (N*log N/(2*I.card)) + 1 + log 3 - η)

/-- Simultaneous length and support constraints on every sample meeting the test. -/
def pairOrderLaw : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∀ᶠ N : ℕ in atTop, ∀ k : ℕ, ∀ I ⊆ Ico N (2*N-2*k),
    I.Nonempty → ∀ ε : ℝ, 0 < ε →
    ((k:ℝ)+1)*I.card*(log (N*log N/(2*I.card)) + 1 - ε) ≤ sampleCost I (pairWord k) →
    let B := log (log N) + 1 - log 2 + log ((N:ℝ)/I.card) - ε
    B ≤ k*(log 3 - η + ε) ∧ ((k:ℝ)+1)*B ≤ log I.card

end RokickiConstant.GapCarry
