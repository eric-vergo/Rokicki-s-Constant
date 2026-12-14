/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.DeletionOrderTargets
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Minpoly.IsConjRoot

/-! # A second common root of the rational relations of an irrational input -/

open Polynomial
namespace RokickiConstant.SparseDeletion

theorem second_root {α : ℝ} (ha : Irrational α) :
    ∃ z : ℂ, z ≠ α ∧ ∀ P : ℚ[X], aeval α P = 0 → aeval z P = 0 := by
  by_cases h : IsIntegral ℚ (α : ℂ)
  · have hs : IsSeparable ℚ (α : ℂ) :=
      PerfectField.separable_of_irreducible (minpoly.irreducible h)
    have he : (α : ℂ) ∉ (⊥ : Subalgebra ℚ ℂ) := by
      rintro ⟨q, hq⟩
      apply ha.ne_rat q
      apply Complex.ofReal_injective
      simpa using hq.symm
    obtain ⟨z, hz, hc⟩ := (notMem_iff_exists_ne_and_isConjRoot hs
      (IsAlgClosed.splits _)).mp he
    refine ⟨z, hz.symm, fun P hp ↦ ?_⟩
    have hv : aeval (α : ℂ) P = 0 := by
      change aeval (Complex.ofRealHom.toRatAlgHom α) P = 0
      rw [aeval_algHom_apply, hp, map_zero]
    obtain ⟨Q, rfl⟩ := minpoly.dvd ℚ (α : ℂ) hv
    rw [map_mul, hc.aeval_eq_zero, zero_mul]
  · have ht : Transcendental ℚ α := fun he ↦ h
      (he.isIntegral.map Complex.ofRealHom.toRatAlgHom)
    refine ⟨0, Ne.symm (Complex.ofReal_ne_zero.mpr ha.ne_zero), fun P hp ↦ ?_⟩
    have hP : P = 0 := by_contra fun hn ↦ ht ⟨P, hn, hp⟩
    rw [hP, map_zero]

end RokickiConstant.SparseDeletion
