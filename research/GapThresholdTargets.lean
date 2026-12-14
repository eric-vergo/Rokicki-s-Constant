/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.GapForecastWrapTargets

/-! # A one-gap test against arbitrary nonnegative prices on signatures -/

open Filter Finset
namespace RokickiConstant.GapCarry
open ErdosTailOrbit ErdosPrimeSeries

/-- One visit pays its signature's price plus a single surcharge if its
next half-gap exceeds that price. -/
noncomputable def thresholdCost (N L B : ℕ) (t : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Ico N (2*N), (t (signature i L) +
    if t (signature i L) < (blockNumerator (i+L) 1 : ℝ) / 2 then (2:ℝ)^L / B else 0)

/-- Finite test of all reduced denominators through B with one unknown per class. -/
def thresholdCutoffLaw : Prop :=
  ∀ q : ℚ, (q : ℝ) = primeSeries → ∀ N L B : ℕ, q.den ≤ B →
    ∃ t : ℕ → ℝ, (∀ s, 0 ≤ t s) ∧ thresholdCost N L B t ≤
      primeTail (2*N+L) - primeTail (N+L)

/-- Single-gap prediction at any unbounded sequence of cutoffs. -/
def thresholdCriterion : Prop :=
  (∀ b : ℕ, 0 < b → ∃ N L B : ℕ, b ≤ B ∧ ∀ t : ℕ → ℝ, (∀ s, 0 ≤ t s) →
    primeTail (2*N+L) - primeTail (N+L) < thresholdCost N L B t) →
      Irrational primeSeries

end RokickiConstant.GapCarry
