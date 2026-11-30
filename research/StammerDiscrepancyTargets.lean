/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import RokickiConstant.Real

/-! # Quantitative restrictions on repeated words in the original prime digits -/

open Finset Real

namespace RokickiConstant.Stammer

/-- Signed excess of ones over zeros in a word of length `P` starting at `U`. -/
noncomputable def excess (U P : ℕ) : ℝ :=
  2 * ∑ i ∈ range P, (Real.rokickiDigit (U + i) : ℝ) - P

/-- Error scale at the strict prime cutoff for the first `n` digits. -/
noncomputable def scale (c : ℝ) (n : ℕ) : ℝ :=
  let x : ℝ := (oddPrime n - 1 : ℕ)
  x * exp (-c * sqrt (log x))

/-- An imbalance persists through every complete copy. Both endpoints may be at small indices. -/
def repeatedExcessLaw : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ U P R : ℕ,
    (∀ j < R, ∀ i < P, Real.rokickiDigit (U + j * P + i) = Real.rokickiDigit (U + i)) →
      R * |excess U P| ≤ C * (scale c U + scale c (U + R * P))

end RokickiConstant.Stammer
