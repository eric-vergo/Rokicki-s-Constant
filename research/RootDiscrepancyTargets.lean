/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.StammerDiscrepancyTargets

/-! # Square-root discrepancy targets for the original prime digits -/

open Filter Real

namespace RokickiConstant.Stammer

/-- The index-scale loss is the square root of the logarithm times one logarithm. -/
noncomputable def rootIndexError (n : ℕ) : ℝ :=
  sqrt n * (sqrt (log n) * log n)

/-- Uniform bounds on the signed prime-digit excess at both ends of an arbitrary block. -/
def rootPrefixBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ n ≤ N, |excess 0 n| ≤ C * rootIndexError N

/-- In a macroscopic repeated block, the period must pay for the full signed excess
of a single copy. For a balanced word the resulting inequality is automatic. -/
def rootPeriodBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ U P R : ℕ, ∀ δ : ℝ,
    U + R * P ≤ N → δ * N ≤ (R : ℝ) * P →
    (∀ j < R, ∀ i < P, Real.rokickiDigit (U + j * P + i) = Real.rokickiDigit (U + i)) →
    δ * |excess U P| * sqrt N ≤ C * P * (sqrt (log N) * log N)

end RokickiConstant.Stammer
