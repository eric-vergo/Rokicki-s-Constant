/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapRankWordTargets

/-! # Arbitrarily small bases for the support of consecutive signatures -/

open Filter Finset Real
namespace RokickiConstant.GapCarry

/-- At full short depth, all but εN of the starts fit in at most
(c log N)^h words, for every fixed positive c. -/
def wheelWordLimit : Prop :=
  ∀ ε c : ℝ, 0 < ε → 0 < c → ∀ᶠ N : ℕ in atTop, ∀ h : ℕ,
    h ≤ N → h ≤ ε/2*N → log N ≤ (2:ℝ)^h → ∃ I ⊆ Ico N (2*N),
      (∀ i ∈ I, i+h < 2*N) ∧ (1-ε)*N ≤ (I.card:ℝ) ∧
      ((I.image (signatureWord (rankDepth N) 1 h)).card:ℝ) ≤ (c*log N)^h

end RokickiConstant.GapCarry
