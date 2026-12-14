/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PrimeStripObstruction

/-! # A quadratic obstruction for unrestricted prime offsets -/

open Finset

namespace RokickiConstant.GapWords

/-- Count every ordered pair of starts at most once, irrespective of the
number of matching choices of offsets. -/
def freeOffsetLaw : Prop :=
  ∀ (j : ℕ) (S : Finset ℕ), (∀ m ∈ S, shortStrip j m) →
    (S.card : ℝ) ^ 2 / 4 - S.card * (2 * (j : ℝ) ^ 3 + 1) ≤
      stripPairs j S (skippedMatch j)

end RokickiConstant.GapWords
