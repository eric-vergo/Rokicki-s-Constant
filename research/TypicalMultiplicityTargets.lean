/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.WordMultiplicity

/-! # Normality targets for exceptional starts -/

namespace RokickiConstant.GapWords

/-- A tunable scale is exact, and the dyadic tail test suffices. -/
def typicalMultiplicityLaw (d : ℕ → Bit) : Prop :=
  ((∃ k, typicalDiagonal d k) ↔ Normal d) ∧
    (typicalDyadic d → typicalDiagonal d (fun N ↦ Nat.log 2 N + 1))

end RokickiConstant.GapWords
