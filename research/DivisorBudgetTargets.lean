/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.ShellProgressionTargets

/-! # Coefficient bound for the progression errors -/

open Finset

namespace RokickiConstant.MarkedMoments

/-- No omitted modulus is charged in the error term. The scale factor is
the square of the unrestricted zero-shift diagonal. -/
def divisorBudgetLaw : Prop :=
  ∀ R B (E : ℕ → ℝ), (∀ d, 0 ≤ E d) →
    divisorBudget R B E ≤ (ramanujanMain R 1 0)^2 * ∑ d ∈ testModuli R B, E d

end RokickiConstant.MarkedMoments
