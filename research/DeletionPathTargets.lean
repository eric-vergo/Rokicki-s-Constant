/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.DeletionFamily
import Mathlib.Logic.Encodable.Pi

/-! # A continuum of prescribed prime subsequences indexed by infinite paths -/

namespace RokickiConstant.SparseDeletion

/-- A code consists of a length and the code of the prefix at that length. -/
def prefixLabel (x : ℕ → ℕ) (n : ℕ) := Encodable.encode (fun i : Fin n ↦ x i)

def follows (x : ℕ → ℕ) (k : ℕ) : Prop :=
  k.unpair.2 = prefixLabel x k.unpair.1

noncomputable def pathReading (x : ℕ → ℕ) := primeReading (selector (follows x))

/-- Every infinite path gives a sparse deletion. All differences from the
same baseline are algebraically independent, and pair differences are Liouville. -/
def pathLaw : Prop :=
  Sparse baseline ∧ (∀ x, Sparse (selector (follows x))) ∧
    AlgebraicIndependent ℚ (fun x ↦ pathReading x - primeReading baseline) ∧
    (∀ x, Liouville (pathReading x - primeReading baseline)) ∧
    ∀ x y, x ≠ y → Liouville (pathReading x - pathReading y)

end RokickiConstant.SparseDeletion
