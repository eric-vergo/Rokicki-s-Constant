/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.RelativePrimeDensity
import Mathlib.Data.ZMod.Basic

/-! # A joint square constraint at two distinct ramified primes -/

namespace RokickiConstant.FortyTwoNonresidue

/-- Prime moduli at which all 42nd roots of unity exist and two is a 42nd power. -/
def eligible (P : ℕ) : Prop :=
  P.Prime ∧ P % 42 = 1 ∧ ∃ a : ZMod P, a ^ 42 = 2

/-- The two square statuses agree at every eligible prime; the equal sign patterns
have equal relative natural densities. -/
def jointSquareLaw : Prop :=
  (∀ P, eligible P → (IsSquare (3 : ZMod P) ↔ IsSquare (7 : ZMod P))) ∧
    RelativePrimeDensity.HasDensity eligible
      (fun P ↦ IsSquare (3 : ZMod P) ∧ IsSquare (7 : ZMod P)) (1 / 2) ∧
    RelativePrimeDensity.HasDensity eligible
      (fun P ↦ ¬ IsSquare (3 : ZMod P) ∧ ¬ IsSquare (7 : ZMod P)) (1 / 2)

end RokickiConstant.FortyTwoNonresidue
