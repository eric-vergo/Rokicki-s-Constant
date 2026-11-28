/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.MahlerAlgebraicWeightTargets
import Mathlib.RingTheory.DedekindDomain.Ideal.Basic

/-! # Normalizing a finite set of weights over a Dedekind domain -/

open scoped nonZeroDivisors

namespace RokickiConstant

/-- A finite set of fractions containing a nonzero element can be scaled into the
domain without sending every element into a prescribed proper ideal. -/
theorem exists_integral_weights_outside_ideal {A K α : Type*} [CommRing A]
    [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K] [Finite α]
    (P : Ideal A) (hP : P ≠ ⊤) (w : α → K) (hw : ∃ i, w i ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ ∃ v : α → A, (∀ i, algebraMap A K (v i) = c * w i) ∧
      ∃ i, v i ∉ P := by
  classical
  let I : FractionalIdeal A⁰ K := ⟨Submodule.span A (Set.range w),
    FractionalIdeal.isFractional_of_fg (Submodule.fg_span (Set.finite_range w))⟩
  have hmem (i : α) : w i ∈ I := Submodule.subset_span ⟨i, rfl⟩
  have hI : I ≠ 0 := by
    obtain ⟨i, hi⟩ := hw
    intro h
    have hm := hmem i
    rw [h] at hm
    exact hi (by simpa using hm)
  have hnot : ¬ I⁻¹ * I ≤ (P : FractionalIdeal A⁰ K) := by
    rw [inv_mul_cancel₀ hI]
    intro hh
    exact hP ((FractionalIdeal.coeIdeal_eq_one.mp (le_antisymm
      FractionalIdeal.coeIdeal_le_one hh)).trans Ideal.one_eq_top)
  have hex : ∃ c ∈ I⁻¹, ∃ i, c * w i ∉ (P : FractionalIdeal A⁰ K) := by
    by_contra! hn
    apply hnot
    refine FractionalIdeal.mul_le.mpr fun c hc y hy ↦ ?_
    change y ∈ Submodule.span A (Set.range w) at hy
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨i, rfl⟩ := hy; exact hn c hc i
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ a hx
  obtain ⟨c, hc, i, hi⟩ := hex
  have hcv (j : α) : ∃ v : A, algebraMap A K v = c * w j :=
    (FractionalIdeal.mem_one_iff A⁰).mp ((FractionalIdeal.mem_inv_iff hI).mp hc _ (hmem j))
  choose v hv using hcv
  refine ⟨c, ?_, v, hv, i, ?_⟩
  · rintro rfl
    simp at hi
  · intro h
    exact hi (hv i ▸ FractionalIdeal.mem_coeIdeal_of_mem A⁰ h)

end RokickiConstant
