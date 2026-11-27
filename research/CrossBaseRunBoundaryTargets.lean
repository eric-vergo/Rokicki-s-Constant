/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseSparseDenominator
import RokickiConstant.General.GeneratingSeries

/-! # Run-start phases and rational cross-base relations -/

namespace RokickiConstant.CrossBase

/-- Arbitrarily long constant runs start arbitrarily late in residue class
`s` modulo `k`. The preceding opposite digit fixes the actual run boundary. -/
def recurrentRunStart (d : ℕ → ℕ) (k s : ℕ) : Prop :=
  ∀ L N : ℕ, ∃ m : ℕ, N < m ∧ m % k = s ∧ d (m - 1) ≠ d m ∧ ∀ j < L, d (m + j) = d m

/-- A rational offset and coefficients with specified odd parts force a common
residue for all recurrent run starts, for either direction of the transition. -/
def runStartResidueLaw : Prop :=
  ∀ (d : ℕ → ℕ) (k s u v : ℕ) (B C : ℤ) (r : ℚ), (∀ j, d j ≤ 1) → 2 ≤ k →
    Odd B → Odd C → recurrentRunStart d k s →
    (2 : ℝ) ^ u * B * binaryTail d 0 = r + (2 : ℝ) ^ v * C * expansionTail (2 ^ k) d 0 →
    (s + v) % k = u % k

/-- Two distinct recurrent run-start classes would exclude every nontrivial
rational affine relation between the two actual prime readings. -/
def primeRunStartIndependence : Prop :=
  ∀ (k s t : ℕ), 2 ≤ k → s ≠ t → recurrentRunStart Real.rokickiDigit k s →
    recurrentRunStart Real.rokickiDigit k t → ∀ (A B C : ℤ), B ≠ 0 → C ≠ 0 →
    (A : ℝ) + B * Real.rokickiConstant ≠ C * (digitSeries ((2 : ℂ) ^ k)⁻¹).re

end RokickiConstant.CrossBase
