/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapDenseLiftTargets
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # A lower threshold for positive-measure families of readings -/

open Filter Finset Real MeasureTheory
namespace RokickiConstant.GapModel

/-- No monotonicity, fixed residues, or one-sided displacement assumption. -/
def liftReadings (c : ℝ) : Set ℝ :=
  {y | ∃ x : ℕ → ℕ, HasSum (term x) y ∧
    (∃ A : ℝ, 0 < A ∧ ∀ᶠ i in atTop, |(x i:ℝ) - primes i| ≤ A*log i) ∧
    ∀ᶠ n in atTop, edits x primes n * log (log n) ≤ c*n}

/-- A null set can still contain individual rational targets. -/
def liftConverseLaw : Prop :=
  ∀ c : ℝ, 0 ≤ c → c < log 2 → volume (liftReadings c) = 0

end RokickiConstant.GapModel
