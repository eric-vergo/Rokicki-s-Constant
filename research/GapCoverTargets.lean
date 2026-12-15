/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapThinTargets

/-! # Uniform bounds for covers of prime tails at and above the integer scale -/

open Filter Finset Real
namespace RokickiConstant.GapCarry
open ErdosTailOrbit

/-- Starts in a shell covered by intervals with common absolute radius. -/
noncomputable def tailCoverVisits (N : ℕ) (T : Finset ℝ) (r : ℝ) : Finset ℕ := by
  classical
  exact (Ico N (2*N)).filter fun i ↦ ∃ t ∈ T, |gapTail i - t| ≤ r

/-- The count is uniform in radius and in arbitrary finite sets of centers.
The additive unit accounts for integer packet numerators. -/
def coverLaw : Prop :=
  ∀ k : ℕ, 0 < k → ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
    ∀ᶠ N : ℕ in atTop, ∀ r : ℝ, 0 ≤ r → ∀ T : Finset ℝ,
      (T.card:ℝ)^(k+1) * (r+1)^k ≤ c * (log N)^k →
        ((tailCoverVisits N T r).card : ℝ) ≤ ε*N

/-- At any sufficiently small relative scale down to 1/log N, a cover of
fixed positive shell mass requires more than the indicated power of 1/δ. -/
def dimensionLaw : Prop :=
  ∀ s : ℝ, s < 1 → ∀ ε : ℝ, 0 < ε → ∃ d : ℝ, 0 < d ∧
    ∀ᶠ N : ℕ in atTop, ∀ δ : ℝ, 1 ≤ δ*log N → δ ≤ d → ∀ T : Finset ℝ,
      (T.card:ℝ) ≤ (1/δ)^s → ((tailCoverVisits N T (δ*log N)).card : ℝ) ≤ ε*N

end RokickiConstant.GapCarry
