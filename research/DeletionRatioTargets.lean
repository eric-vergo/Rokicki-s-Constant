/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import RokickiConstant.General.ErrorDistribution
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! # Arithmetic obstruction for a prescribed infinite deletion pattern -/

open Filter
namespace RokickiConstant.SparseDeletion

/-- Positions are zero-based. Ratios compare the corresponding one-based positions. -/
def unboundedRatios (u : ℕ → ℕ) : Prop :=
  ∀ B : ℕ, ∃ᶠ k in atTop, B * (u k + 1) < u (k + 1) + 1

/-- Read all remaining digits in order. -/
noncomputable def deletedReading (d u : ℕ → ℕ) : ℝ :=
  binaryTail (d ∘ Nat.nth (fun i ↦ i ∉ Set.range u)) 0

/-- A concrete criterion. Algebraicity of the particular output over the input
field forces transcendence of the irrational input. -/
def deletionRatioLaw : Prop :=
  ∀ d u : ℕ → ℕ, (∀ i, d i ≤ 1) → StrictMono u → (Set.range u)ᶜ.Infinite →
    unboundedRatios u → Irrational (binaryTail d 0) →
    IsAlgebraic (IntermediateField.adjoin ℚ {binaryTail d 0}) (deletedReading d u) →
    Transcendental ℚ (binaryTail d 0)

end RokickiConstant.SparseDeletion
