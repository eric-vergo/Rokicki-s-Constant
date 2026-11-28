/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.MahlerWeightTargets
import Mathlib.NumberTheory.NumberField.Basic

/-! # Mahler dilations of series with algebraic prime weights -/

namespace RokickiConstant

/-- Every nonconstant finite algebraic weight on the reduced residue classes yields
independent native prime dilations, over the full ambient rational function field. -/
def AlgebraicWeightMahlerLaw : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (q : ℕ) [NeZero q] (b : ℕ) (hb : 2 ≤ b)
    (w : (ZMod q)ˣ → K), (∀ u, IsAlgebraic ℚ (w u)) → (∃ u v, w u ≠ w v) →
      IndependentNativeWeightDilates K b (by omega) w

/-- Ordinary nonprincipal complex-valued Dirichlet characters at their native moduli
have no rational-function relation among one and their iterated radix dilations. -/
def ComplexCharacterMahlerLaw : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
    ∀ (b : ℕ) (hb : 2 ≤ b), IndependentNativeWeightDilates (q := q) ℂ b (by omega)
      (fun u ↦ χ (u : ZMod q))

end RokickiConstant
