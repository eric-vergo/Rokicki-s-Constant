/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapRankStrideTargets

/-! # The consecutive obstruction when word length is fixed before the shell -/

open Filter Finset Real
namespace RokickiConstant.GapCarry

/-- Retain the initial letter in the support bound. The constant is independent
of h and N. No restriction of the form log N ≤ 2^h is imposed here. -/
def wheelWordUniform : Prop :=
  ∀ ε c : ℝ, 0 < ε → 0 < c → ∃ C : ℝ, 0 < C ∧
    ∀ᶠ N : ℕ in atTop, ∀ h : ℕ, 0 < h → h ≤ N → h ≤ ε/2*N →
    ∃ I ⊆ Ico N (2*N), (∀ i ∈ I, i+h < 2*N) ∧ (1-ε)*N ≤ (I.card:ℝ) ∧
      ((I.image (signatureWord (rankDepth N) 1 h)).card:ℝ) ≤ C*log N*(c*log N/4)^h

/-- For every positive base and every fixed threshold, the phase-tagged
moment at stride one exceeds that threshold for every sufficiently large
fixed transition count h and then all sufficiently late shells. -/
def consecutiveMomentLaw : Prop :=
  ∀ c B : ℝ, 0 < c → 0 < B → ∀ᶠ h : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
    B * (N:ℝ)^2 < (c*log N)^(h+1)*rankPeriod N*taggedSquares N 1 h

end RokickiConstant.GapCarry
