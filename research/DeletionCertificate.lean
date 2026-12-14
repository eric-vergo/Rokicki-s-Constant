/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.DeletionIntervals
import research.PolynomialHeightReflection
import Mathlib.LinearAlgebra.Matrix.Determinant.Misc

/-! # Kernel-checkable certificates for a quadratic prefix interval -/

open Matrix Finset
namespace RokickiConstant.SparseDeletion

def gridPower (A : ℕ) (j : Fin 3) : ℕ := A^j.val * maskScale^(2-j.val)

def maskMatrix (A : ℕ) (q : Fin 3 → ℕ) : Matrix (Fin 3) (Fin 3) ℤ :=
  fun i j ↦ if j.val = 0 then q i else
    ((q i * (gridPower A j + gridPower (A+1) j) + maskScale^2) / (2 * maskScale^2) : ℕ)

def detThree (A : Matrix (Fin 3) (Fin 3) ℤ) : ℤ :=
  A 0 0 * A 1 1 * A 2 2 - A 0 0 * A 1 2 * A 2 1
    - A 0 1 * A 1 0 * A 2 2 + A 0 1 * A 1 2 * A 2 0
    + A 0 2 * A 1 0 * A 2 1 - A 0 2 * A 1 1 * A 2 0

def validRows (A : ℕ) (q : Fin 3 → ℕ) : Prop :=
  let M := maskMatrix A q
  detThree M ≠ 0 ∧ ∀ i, (2^3690 : ℤ) * ∑ j, Height.coordinateResidual
    (M i 0) (M i j) (gridPower A j) (gridPower (A+1) j) (maskScale^2) < (maskScale^2 : ℕ)

instance (A : ℕ) (q : Fin 3 → ℕ) : Decidable (validRows A q) := by
  unfold validRows
  dsimp only
  infer_instance

theorem gridPower_spec (A : ℕ) (j : Fin 3) :
    gridPower A j * maskScale^j.val = A^j.val * maskScale^2 := by
  rw [gridPower, mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega : j.val ≤ 2)]

theorem intervalExclusion_of_rows {A : ℕ} (q : Fin 3 → ℕ) (h : validRows A q) :
    intervalExclusion A := by
  intro x hl hu
  have hs : 0 < maskScale := by unfold maskScale; positivity
  apply Height.excludesHeight_of_integer_checks hs (pow_pos hs 2) (gridPower A)
    (gridPower (A+1)) (maskMatrix A q) _ _ (fun j ↦ (gridPower_spec A j).le)
    (fun j ↦ (gridPower_spec (A+1) j).ge) _ hl hu
  · rw [Matrix.det_fin_three]
    exact h.1
  · intro i
    simp [maskMatrix]
  · simpa only [Nat.cast_pow, Nat.cast_ofNat] using h.2

end RokickiConstant.SparseDeletion
