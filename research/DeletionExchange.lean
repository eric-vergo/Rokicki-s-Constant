/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.DeletionExchangeTargets
import research.DeletionPath

/-! # Algebraic independence of all but one reading -/

open Algebra
namespace RokickiConstant.SparseDeletion

private theorem algebraic_member {S : Set ℝ} {x : ℝ} (hx : x ∈ S) :
    IsAlgebraic (adjoin ℚ S) x :=
  isAlgebraic_algebraMap (⟨x, subset_adjoin hx⟩ : adjoin ℚ S)

private theorem translate_option {ι : Type} (b : ℝ) (y : ι → ℝ)
    (h : AlgebraicIndependent ℚ (fun o : Option ι ↦ o.elim b (fun i ↦ y i - b))) :
    AlgebraicIndependent ℚ (fun o : Option ι ↦ o.elim b y) := by
  let x := fun o : Option ι ↦ o.elim b (fun i ↦ y i - b)
  refine algebraicIndependent_of_set_of_finite {none}
    ((algebraicIndependent_singleton_iff ⟨none, rfl⟩).mpr (h.transcendental none)) ?_
  intro t _ _ o ho ht
  obtain _ | i := o
  · exact (ho rfl).elim
  intro ha
  let S : Set (Option ι) := {some i}ᶜ
  have hb : IsAlgebraic (adjoin ℚ (x '' S)) b :=
    algebraic_member (S := x '' S) ⟨none, by simp [S], rfl⟩
  apply h.transcendental_adjoin (s := S) (i := some i) (by simp [S])
  change IsAlgebraic _ (y i - b)
  refine IsAlgebraic.sub (ha.adjoin_of_forall_isAlgebraic ?_) hb
  rintro _ ⟨⟨_ | j, hj, rfl⟩, _⟩
  · exact hb
  have hjS : some j ∈ S := fun he ↦ ht ((show some j = some i from he) ▸ hj)
  have hd : IsAlgebraic (adjoin ℚ (x '' S)) (y j - b) :=
    algebraic_member (S := x '' S) ⟨some j, hjS, rfl⟩
  simpa using hd.add hb

theorem translatedLaw_proof : translatedLaw := by
  intro ι b y h
  by_cases hy : AlgebraicIndependent ℚ y
  · exact Or.inl hy
  right
  by_contra hn
  apply hy
  refine algebraicIndependent_of_finite_type' (algebraMap ℚ ℝ).injective ?_
  intro t _ _ i hi ha
  let x := fun j ↦ y j - b
  let S : Set ι := {i}ᶜ
  have hb : Transcendental (adjoin ℚ (x '' S)) b := by
    intro hb
    apply h.transcendental_adjoin (s := S) (i := i) (by simp [S])
    refine IsAlgebraic.sub (ha.adjoin_of_forall_isAlgebraic ?_) hb
    rintro _ ⟨⟨j, hj, rfl⟩, _⟩
    have hjS : j ∈ S := fun he ↦ hi ((show j = i from he) ▸ hj)
    have hd : IsAlgebraic (adjoin ℚ (x '' S)) (y j - b) :=
      algebraic_member (S := x '' S) ⟨j, hjS, rfl⟩
    simpa using hd.add hb
  refine hn ⟨i, translate_option b (fun j : S ↦ y j) ?_⟩
  apply ((h.comp ((↑) : S → ι) Subtype.val_injective).option_iff_transcendental b).mpr
  rw [Set.image_eq_range] at hb
  exact hb

/-- Among the baseline and all infinite paths, one omission suffices. -/
theorem path_exchange :
    AlgebraicIndependent ℚ pathReading ∨ ∃ i : ℕ → ℕ,
      AlgebraicIndependent ℚ (fun o : Option {j : ℕ → ℕ // j ≠ i} ↦
        o.elim (primeReading baseline) (fun j ↦ pathReading j.val)) :=
  translatedLaw_proof _ _ pathLaw_proof.2.2.1

end RokickiConstant.SparseDeletion
