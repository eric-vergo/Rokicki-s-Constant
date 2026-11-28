/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Finite height exclusions for real integer-polynomial relations -/

open Finset

namespace RokickiConstant.Height

/-- Every nonzero integer coefficient vector of length d+1 and maximum height at most H
has nonzero value at x. The coordinate of index zero is the constant coefficient. -/
def ExcludesHeight (x : ℝ) (d H : ℕ) : Prop :=
  ∀ a : Fin (d+1) → ℤ, a ≠ 0 → (∀ j, (a j).natAbs ≤ H) →
    ∑ j, (a j : ℝ) * x ^ j.val ≠ 0

/-- Each integer row approximates a common multiple of the powers, including power zero.
Full rank and row error strictly less than one after scaling certify the exclusion. -/
def rowCertificateLaw : Prop := ∀ (x : ℝ) (d H : ℕ) (A : Matrix (Fin (d+1)) (Fin (d+1)) ℤ),
  A.det ≠ 0 → (∀ i, (H : ℝ) * ∑ j, |(A i 0 : ℝ) * x ^ j.val - A i j| < 1) →
    ExcludesHeight x d H

end RokickiConstant.Height
