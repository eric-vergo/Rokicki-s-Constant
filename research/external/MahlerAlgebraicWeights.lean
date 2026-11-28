/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.MahlerAlgebraicWeights
import research.external.Shiu

/-! # Independent Mahler dilations of native algebraic prime weights -/

namespace RokickiConstant.External

/-- All nonconstant algebraic weights on reduced residue classes give independent dilations. -/
theorem algebraicWeightMahlerLaw : AlgebraicWeightMahlerLaw := by
  intro K _ _ q _ b hb w hw hn
  obtain ⟨u, v, huv⟩ := hn
  exact (shiuHypothesis (NeZero.pos q)).independentNativeWeightDilates_of_isAlgebraic hb w hw huv

/-- The formal series of every nonprincipal complex Dirichlet character has independent dilations. -/
theorem complexCharacterMahlerLaw : ComplexCharacterMahlerLaw := by
  intro q _ χ hχ b hb
  exact (shiuHypothesis (NeZero.pos q)).independentNativeWeightDilates_complexCharacter hb χ hχ

end RokickiConstant.External

#print axioms RokickiConstant.External.algebraicWeightMahlerLaw
#print axioms RokickiConstant.External.complexCharacterMahlerLaw
