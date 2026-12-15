/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapRankWordTargets

/-! # Subcritical support and collisions of fixed signature words -/

open Filter Finset Real
namespace RokickiConstant.GapCarry

/-- Uniform over packet depths covering the logarithmic scale. -/
def wordSpreadLaw : Prop :=
  ∀ d h : ℕ, 0 < d → ∀ s : ℝ, s < (h:ℝ)+1 → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ N : ℕ in atTop, ∀ L ≤ N, log N ≤ (2:ℝ)^L →
      ∀ I ⊆ Ico N (2*N), ((I.image (signatureWord L d h)).card:ℝ) ≤ (log N)^s →
        (I.card:ℝ) ≤ ε*N

/-- Removing a vanishing fraction gives the full exponent for the phase-tagged
second moment, with the phase overhead included and self-pairs retained. -/
def wordTrimLaw : Prop :=
  ∀ d h : ℕ, 0 < d → ∀ s : ℝ, s < (h:ℝ)+1 → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ N : ℕ in atTop, ∃ I ⊆ Ico N (2*N-d*h),
      (N:ℝ) - I.card ≤ ε*N ∧
      (log N)^s * rankPeriod N *
        (∑ w ∈ I.image (taggedWord N d h),
          ((I.filter fun i ↦ taggedWord N d h i = w).card:ℝ)^2) ≤ (N:ℝ)^2

end RokickiConstant.GapCarry
