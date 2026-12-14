/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PrimeKernelTargets

/-! # Lower bound for the centered prime mixed kernel -/

open Finset Real
namespace RokickiConstant.MarkedMoments

/-- Sum over all prime test moduli before an asymptotic choice of H. -/
def primeKernelLowerLaw : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ X Z H : ℕ, ∀ m : ℝ, 3 ≤ X → X ≤ Z → 4 ≤ Z → 2 ≤ H →
    2 * H < X → ((8 * H : ℕ) : ℝ) ≤ sqrt Z → |m| ≤ 1 →
    centeredCount X Z m * (H * ∑ ℓ ∈ testPrimes H, 1 / (ℓ - 1 : ℝ)) -
      2 * sqrt (2 * H) * ((2 * (C * primitiveScale Z (8 * H : ℕ)) +
        2 * sqrt Z * log Z * ((8 * H : ℕ) : ℝ)^2) / log X) ≤
      ∑ ℓ ∈ testPrimes H, primeKernel X Z H ℓ m

end RokickiConstant.MarkedMoments
