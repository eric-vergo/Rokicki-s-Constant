/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PrimeCompletionTargets
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The Gram matrix of a translated nonprincipal prime character -/

open Finset
open scoped ComplexConjugate

namespace RokickiConstant.MarkedMoments

variable {ℓ : ℕ} [Fact ℓ.Prime] {χ : DirichletCharacter ℂ ℓ}

theorem primeCharacterGram (hχ : χ ≠ 1) (a b : ZMod ℓ) :
    ∑ x : ZMod ℓ, χ (x-a) * conj (χ (x-b)) = (if a = b then (ℓ : ℂ) else 0) - 1 := by
  have hc (x : ZMod ℓ) : conj (χ x) = χ x⁻¹ := by
    exact (MulChar.star_apply' χ x).trans (MulChar.inv_apply' χ x)
  by_cases hab : a = b
  · subst a
    have he (x : ZMod ℓ) : χ (x-b) * conj (χ (x-b)) =
        1 - (if x = b then 1 else 0) := by
      by_cases hx : x = b
      · simp [hx, MulChar.map_zero]
      · rw [hc, ← map_mul, mul_inv_cancel₀ (sub_ne_zero.mpr hx), map_one]
        simp [hx]
    simp_rw [he]
    simp [sum_sub_distrib, ZMod.card]
  let c := b-a
  let inv : ZMod ℓ ≃ ZMod ℓ := ⟨Inv.inv, Inv.inv, inv_inv, inv_inv⟩
  let e : ZMod ℓ ≃ ZMod ℓ := (((Equiv.addRight (-b)).trans inv).trans
    (Equiv.mulLeft₀ c (sub_ne_zero.mpr (Ne.symm hab)))).trans (Equiv.addLeft 1)
  have he (x : ZMod ℓ) : e x = 1 + c * (x-b)⁻¹ := by rw [sub_eq_add_neg]; rfl
  have hp (x : ZMod ℓ) : χ (x-a) * conj (χ (x-b)) = χ (e x) - (if x = b then 1 else 0) := by
    by_cases hx : x = b
    · simp [hx, he, MulChar.map_zero]
    have hm : x-b ≠ 0 := sub_ne_zero.mpr hx
    rw [hc, ← map_mul, he]
    simp only [hx, ↓reduceIte, sub_zero]
    congr 1
    dsimp [c]
    field_simp
    ring
  simp_rw [hp]
  rw [sum_sub_distrib, e.sum_comp, MulChar.sum_eq_zero_of_ne_one hχ]
  simp [hab]

end RokickiConstant.MarkedMoments
