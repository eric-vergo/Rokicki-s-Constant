/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.RaceBVTargets
import Mathlib.NumberTheory.Harmonic.Bounds

/-! # Uniform bounds for folded divisor weights -/

open Finset Filter Topology ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace RokickiConstant.MarkedMoments

/-- Nonnegative summand in the unrestricted diagonal. -/
noncomputable def diagonalMass : ArithmeticFunction ℝ :=
  ⟨fun d ↦ (μ d : ℝ)^2 / d.totient, by simp⟩

/-- Estimates uniform in the cutoff R and excluded modulus B. -/
def foldedMassLaw : Prop :=
  (∀ R, ∑ d ∈ Icc 1 R, (diagonalMass d)^2 ≤ Real.exp 2) ∧
  (∀ R B, ramanujanMain R B 0 ≤ Real.exp 2 * harmonic R) ∧
  (∀ R B H, ∑ k ∈ range H, |foldedWeight (ramanujanWeight R B) k| ≤
    2 * Real.exp 6 * harmonic (4 * H))

/-- A small normalized logarithmic width suffices to remove the folded sum. -/
def foldedScaleLaw : Prop :=
  ∀ (H R B Y Z : ℕ → ℕ),
    Tendsto (fun n ↦ mainScale n (Y n) (Z n) *
      (1 + Real.log ((4 * H n : ℕ) : ℝ))) atTop (𝓝 0) →
    Tendsto (fun n ↦ |mainScale n (Y n) (Z n)| * ∑ k ∈ range (H n),
      |foldedWeight (ramanujanWeight (R n) (B n)) k|) atTop (𝓝 0)

end RokickiConstant.MarkedMoments
