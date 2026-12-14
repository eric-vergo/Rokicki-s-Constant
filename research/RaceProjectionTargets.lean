/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.RaceShiftTargets

/-! # Exact equality between translated test products and shifted correlations -/

open Finset

namespace RokickiConstant.MarkedMoments

/-- Real part of the unit modulation at frequency one quarter. -/
def turnRe (n : ℕ) : ℝ := if n % 4 = 0 then 1 else if n % 4 = 2 then -1 else 0

/-- Imaginary part of the unit modulation at frequency one quarter. -/
def turnIm (n : ℕ) : ℝ := if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0

/-- Sum on (x-H,x] after extension by zero outside [0,T). -/
noncomputable def testWindow (T H : ℕ) (q A : ℕ → ℝ) (x : ℕ) : ℝ :=
  ∑ i ∈ range T, if x ∈ Ico i (i + H) then q i * A i else 0

/-- Average of the two orientations of a shifted product, with both
positions in the same sample. -/
noncomputable def symShift (T : ℕ) (A B : ℕ → ℝ) (h : ℕ) : ℝ :=
  (∑ i ∈ range T, if i + h < T then
    A i * B (i+h) + A (i+h) * B i else 0) / 2

/-- Real inner product of all modulated windows with exact endpoint support. -/
noncomputable def windowProduct (T H : ℕ) (A B : ℕ → ℝ) : ℝ :=
  ∑ x ∈ range (T + H), (testWindow T H turnRe A x * testWindow T H turnRe B x +
    testWindow T H turnIm A x * testWindow T H turnIm B x)

/-- No symmetry between A and B, positivity of H, or bound H ≤ T is needed. -/
def raceProjectionLaw : Prop :=
  ∀ T H A B, windowProduct T H A B = H * shiftProjection H (symShift T A B)

end RokickiConstant.MarkedMoments
