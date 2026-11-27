/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import Mathlib

/-! # Rotation of the three binary branches at denominator fifteen -/

open Finset

namespace RokickiConstant.CrossBase

/-- Adding the numerator to a branch index, modulo three. -/
def fifteenthsRotate (N : ℤ) (j : Fin 3) : Fin 3 :=
  ⟨((N + (j : ℕ)) % 3).toNat, by
    have he := Int.emod_lt_of_pos (N + (j : ℕ)) (by decide : (0 : ℤ) < 3)
    omega⟩

theorem fifteenthsRotate_cast (N : ℤ) (j : Fin 3) :
    ((fifteenthsRotate N j : ℕ) : ℤ) = (N + (j : ℕ)) % 3 :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide : (3 : ℤ) ≠ 0))

/-- Shifting by `2P` binary digits adds the unresolved numerator to the branch index.
The phase denominator condition only requires this when `P` is even. -/
theorem fifteenths_numerator_rotate (P : ℕ) (N : ℤ) (j : Fin 3) :
    let D := (4 : ℤ) ^ P - 1
    4 ^ P * (N + (j : ℕ) * D) ≡ N + (fifteenthsRotate N j : ℕ) * D [ZMOD 3 * D] := by
  let D := (4 : ℤ) ^ P - 1
  change (4 : ℤ) ^ P * (N + (j : ℕ) * D) ≡ N + (fifteenthsRotate N j : ℕ) * D [ZMOD 3 * D]
  have hD : 3 ∣ D := by
    dsimp [D]
    have h := (show (1 : ℤ) ≡ 4 [ZMOD 3] by decide).pow P
    exact Int.modEq_iff_dvd.mp (by simpa using h)
  obtain ⟨Q, hQ⟩ := hD
  let A : ℤ := N + (j : ℕ)
  let R : ℤ := A / 3
  have he : ((fifteenthsRotate N j : ℕ) : ℤ) = A - 3 * R := by
    rw [fifteenthsRotate_cast]
    have hh := Int.emod_add_mul_ediv A 3
    omega
  apply Int.modEq_iff_dvd.mpr
  refine ⟨-(R + (j : ℕ) * Q), ?_⟩
  rw [he, show (4 : ℤ) ^ P = D + 1 by dsimp [D]; ring, hQ]
  dsimp [A]
  ring

/-- One branch lies below one third and two lie below two thirds when the
three normalized values are evenly spaced. -/
theorem fifteenths_three_threshold_counts {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    (∑ j : Fin 3, if (u + (j : ℕ)) / 3 < 1 / 3 then 1 else 0 : ℕ) = 1 ∧
    (∑ j : Fin 3, if (u + (j : ℕ)) / 3 < 2 / 3 then 1 else 0 : ℕ) = 2 := by
  have h01 : u / 3 < 1 / 3 := by linarith [hu.2]
  have h11 : ¬ (u + 1) / 3 < 1 / 3 := by linarith [hu.1]
  have h21 : ¬ (u + 2) / 3 < 1 / 3 := by linarith [hu.1]
  have h02 : u / 3 < 2 / 3 := by linarith [hu.2]
  have h12 : (u + 1) / 3 < 2 / 3 := by linarith [hu.2]
  have h22 : ¬ (u + 2) / 3 < 2 / 3 := by linarith [hu.1]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, Nat.cast_zero,
    Nat.cast_succ, add_zero, zero_add, one_add_one_eq_two, h01, h11, h21, h02, h12,
    h22, ite_true, ite_false, and_self]

/-- The top binary digit among the branch values is present once plus the top
binary digit of the undivided value. -/
theorem fifteenths_three_binary_count {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    (∑ j : Fin 3, if 1 / 2 ≤ (u + (j : ℕ)) / 3 then 1 else 0 : ℕ) =
      1 + (if 1 / 2 ≤ u then 1 else 0) := by
  have h0 : ¬ 1 / 2 ≤ u / 3 := by linarith [hu.2]
  have h1 : 1 / 2 ≤ (u + 1) / 3 ↔ 1 / 2 ≤ u := by constructor <;> intro h <;> linarith
  have h2 : 1 / 2 ≤ (u + 2) / 3 := by linarith [hu.1]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, Nat.cast_zero,
    Nat.cast_succ, add_zero, zero_add, one_add_one_eq_two, h0, h1, h2, ite_true, ite_false,
    Nat.add_comm]

end RokickiConstant.CrossBase

#print axioms RokickiConstant.CrossBase.fifteenths_numerator_rotate
#print axioms RokickiConstant.CrossBase.fifteenths_three_threshold_counts
#print axioms RokickiConstant.CrossBase.fifteenths_three_binary_count
