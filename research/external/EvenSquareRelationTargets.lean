/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.external.EvenSquareBias

/-! # Rational relations between the probabilities of different even radices -/

open Finset
namespace RokickiConstant.EvenSquares

/-- The retained and original binary prefixes end just before their common tail. -/
noncomputable def correction (b : ℕ) : ℚ :=
  ((∑ i ∈ range b, (bit b i : ℚ) * 2 ^ (b - 1 - i)) -
    (∑ i ∈ range (b + deletions b), (Real.rokickiDigit i : ℚ) *
      2 ^ (b + deletions b - 1 - i))) / 2 ^ b

/-- A finite rational relation, optionally including a constant term, amounts to two
finite checks on the deletion counts and prefix corrections. -/
def relationLaw : Prop :=
  ∀ S : Finset ℕ, (∀ b ∈ S, 2 ≤ b ∧ Even b) → ∀ (c : ℕ → ℚ) (a : ℚ),
    ((a : ℝ) + ∑ b ∈ S, (c b : ℝ) * classMass b = 0 ↔
      (∑ b ∈ S, c b * 2 ^ deletions b) = 0 ∧ a + ∑ b ∈ S, c b * correction b = 0)

/-- The rational span of the limiting probabilities themselves. -/
noncomputable def probabilitySpan : Submodule ℚ ℝ :=
  Submodule.span ℚ (classMass '' {b | 2 ≤ b ∧ Even b})

/-- The distinct eligible populations together give a two-dimensional rational span. -/
def spanLaw : Prop :=
  probabilitySpan = Submodule.span ℚ ({1, Real.rokickiConstant} : Set ℝ) ∧
  Module.finrank ℚ probabilitySpan = 2

end RokickiConstant.EvenSquares
