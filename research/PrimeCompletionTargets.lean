/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.Analysis.Real.Sqrt

/-! # Finite completion of the signed triangular character sum -/

open Finset
open scoped ComplexConjugate

namespace RokickiConstant.MarkedMoments

/-- Grouping pairs of indices by their signed difference gives multiplicity
H − |h|, with h = j − i. The argument of the character is −h. -/
noncomputable def characterWindow {ℓ : ℕ} (χ : DirichletCharacter ℂ ℓ) (H : ℕ)
    (z : ℂ) : ℂ :=
  ∑ i ∈ range H, ∑ j ∈ range H, χ ((i : ZMod ℓ) - j) * (conj (z^i) * z^j)

/-- The Gram matrix and the two quarter twists, allowing the entire
residue system as a window. -/
def primeCompletionLaw : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (χ : DirichletCharacter ℂ ℓ), χ ≠ 1 →
    (∀ a b : ZMod ℓ, ∑ x : ZMod ℓ, χ (x-a) * conj (χ (x-b)) =
      (if a = b then (ℓ : ℂ) else 0) - 1) ∧
    ∀ H ≤ ℓ, (∀ z : ℂ, ‖z‖ = 1 → ‖characterWindow χ H z‖ ≤ H * Real.sqrt ℓ) ∧
      ‖(characterWindow χ H Complex.I + characterWindow χ H (-Complex.I)) / 2‖ ≤
        H * Real.sqrt ℓ

end RokickiConstant.MarkedMoments
