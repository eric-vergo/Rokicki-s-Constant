/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.QuarticNonresidueTargets

/-! # Coincidence of the first failed quadratic and quartic tests -/

namespace RokickiConstant.QuarticNonresidue

/-- At odd-prime rank t, coincidence requires all preceding tests to be fourth powers
and the final test to be a nonsquare. -/
def coincidenceAt (t P : ℕ) : Prop :=
  ∀ i : Fin (t + 1), HasStatus P (oddPrime i)
    (if i = Fin.last t then .nonsquare else .fourth)

/-- The coincidence mass at rank t is half the mass of t preceding fourth powers. -/
theorem coincidenceAt_density (h : FiniteSplittingLaw) (t : ℕ) :
    HasDensity (coincidenceAt t) ((1 / 4 : ℝ) ^ t * (1 / 2)) := by
  have H := h (t+1) (fun i ↦ if i = Fin.last t then .nonsquare else .fourth)
  convert H using 1
  · rfl
  rw [Fin.prod_univ_castSucc]
  simp

end RokickiConstant.QuarticNonresidue
