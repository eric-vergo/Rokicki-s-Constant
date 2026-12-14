/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.FoldedMassTargets

/-! # Elementary lower estimates for the truncated diagonal -/

namespace RokickiConstant.MarkedMoments

/-- The full diagonal dominates the harmonic sum. Removing one prime costs at
most its local factor times an upper bound on the full sum. -/
def massFloorLaw : Prop :=
  (∀ R, (harmonic R : ℝ) ≤ ramanujanMain R 1 0) ∧
  (∀ R B, B = 1 ∨ Nat.Prime B →
    (1 - Real.exp 2 / ((B : ℝ) - 1)) * harmonic R ≤ ramanujanMain R B 0) ∧
  (∀ R B (t : ℝ), 0 ≤ t → t ≤ ramanujanMain R B 0 →
    ∃ r ≤ R, t ≤ ramanujanMain r B 0 ∧ ramanujanMain r B 0 ≤ t + 1)

end RokickiConstant.MarkedMoments
