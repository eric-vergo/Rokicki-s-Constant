/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.CarryBlockTargets

/-! # Five local choices for a sparse sum with no forced binary equality -/

namespace RokickiConstant.MixedPower

/-- Interpret a two-bit binary integer as a base-four word. -/
def sparseTile (a : ℕ) : ℕ := 4 * (a / 2) + a % 2

/-- The two-bit lane values, earliest lane first. -/
def tileChoices : Finset (ℕ × ℕ × ℕ × ℕ) :=
  {(0,0,0,0),(0,2,3,1),(1,1,1,1),(1,1,2,0),(1,3,0,2)}

/-- All five choices satisfy the exact sparse relation. -/
def tileIdentityLaw : Prop :=
  tileChoices.card = 5 ∧ ∀ t ∈ tileChoices,
    2*(sparseTile t.1 + sparseTile t.2.1) =
      sparseTile t.2.2.1 + 3*sparseTile t.2.2.2

/-- Distance at most ε from an integer. -/
def nearInt (x ε : ℝ) : Prop := ∃ a : ℤ, |x-a| ≤ ε

/-- If every choice hits one small interval modulo one, all lane increments
times four must be close to integers. The coefficients are arbitrary. -/
def tileSeparationLaw : Prop :=
  ∀ a b c d x ε : ℝ, 0 ≤ ε →
    (∀ t ∈ tileChoices, nearInt
      (x + t.1*a + t.2.1*b + t.2.2.1*c + t.2.2.2*d) ε) →
    nearInt (4*a) (22*ε) ∧ nearInt (4*b) (22*ε) ∧
    nearInt (4*c) (22*ε) ∧ nearInt (4*d) (22*ε)

end RokickiConstant.MixedPower
