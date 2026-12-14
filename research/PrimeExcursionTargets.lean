/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PrimeWindowTargets

/-! # A centered excursion in a dyadic prime shell -/

open Finset Filter Real
namespace RokickiConstant.MarkedMoments

/-- Total reciprocal mass of the prime test moduli. -/
noncomputable def primeMass (H : ℕ) : ℝ :=
  ∑ ℓ ∈ testPrimes H, 1 / (ℓ - 1 : ℝ)

/-- A purely finite implication. The lower mixed bound uses the same centered
segment parameter m as the conclusion. -/
def finiteExcursionLaw : Prop :=
  ∀ X H : ℕ, ∀ L m : ℝ, 3 ≤ X → 2 ≤ H → 4 * H^3 ≤ X → 0 < L →
    1 / (4 * L) ≤ primeMass H →
    H * X * primeMass H / (4 * L) ≤ ∑ ℓ ∈ testPrimes H, primeKernel X (2 * X) H ℓ m →
    ∃ x < 2 * X, (H : ℝ) ≤ 1024 * L^3 * (primeSegment X (2 * X) H x m)^2

/-- The common width does not depend on the chosen centering. -/
noncomputable def powerWidth (X : ℕ) : ℕ :=
  ⌊(X : ℝ) ^ (1/3 : ℝ) / log X ^ 13⌋₊

/-- Square formulation of an X^(1/6)/(log X)^8 excursion uniform in |m| ≤ 1. -/
def powerExcursionLaw : Prop :=
  ∀ᶠ X : ℕ in atTop, ∀ m : ℝ, |m| ≤ 1 → ∃ x < 2 * X,
    (X : ℝ) ^ (1/3 : ℝ) ≤
      2048 * log X ^ 16 * (primeSegment X (2 * X) (powerWidth X) x m)^2

end RokickiConstant.MarkedMoments
