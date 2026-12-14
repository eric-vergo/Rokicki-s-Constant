/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.DeletionFamily
import research.PolynomialHeightTargets

/-! # A finite obstruction to algebraic candidates on the fixed prime schedule -/

namespace RokickiConstant.SparseDeletion

/-- All masks, including infinite and noncomputable ones, are subject to the
same exclusion. Height includes the constant coefficient. -/
def quadraticMaskLaw : Prop :=
  ∀ a : ℕ → Prop, Height.ExcludesHeight (primeReading (selector a)) 2 (2^3690)

end RokickiConstant.SparseDeletion
