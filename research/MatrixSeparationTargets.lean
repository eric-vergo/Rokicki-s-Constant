/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CharacterMatrixTests

/-! # Necessary variation between two archimedean images of a matrix -/

open scoped Matrix.Norms.Frobenius

namespace RokickiConstant

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- To lose rank while staying within a total error of one, the two embedded
matrices must differ in at least as many independent directions as are lost. -/
def rankVariation (A B : Matrix I I ℂ) : Prop :=
  ∀ C : Matrix I I ℂ, ‖1 - A‖ + ‖B - C‖ < 1 →
    Fintype.card I ≤ (A - B).rank + C.rank

/-- A fixed matrix plus a scalar multiple of a second matrix, evaluated at two values. -/
def affineRankVariation (R M : Matrix I I ℂ) : Prop :=
  ∀ (z w : ℂ) (C : Matrix I I ℂ),
    ‖1 - (R + z • M)‖ + ‖R + w • M - C‖ < 1 → Fintype.card I ≤ M.rank + C.rank

end RokickiConstant
