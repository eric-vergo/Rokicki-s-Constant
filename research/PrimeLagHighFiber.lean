/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagHighMomentTargets
import research.PrimeLagBandAnchor

/-! # Decomposing arbitrary repeated offsets by their equality relations -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Band.High

variable {m l H : ℕ}

/-- A Boolean relation records the complete pattern of coincidences. -/
def shape (x : Fin l → ℕ) : Fin l → Fin l → Bool := fun i j ↦ decide (x i = x j)

theorem shape_eq (x z : Fin l → ℕ) :
    shape x = shape z ↔ ∀ i j, x i = x j ↔ z i = z j := by
  simp [shape,funext_iff]

private theorem index_shape (z : Fin l → ℕ) :
    ∃ m : ℕ, ∃ σ : Fin l → Fin m, Function.Surjective σ ∧
      ∀ i j, z i = z j ↔ σ i = σ j := by
  let S := univ.image z
  let f := Fintype.equivFin ↥S
  let g (i) : ↥S := ⟨z i,mem_image_of_mem _ (mem_univ _)⟩
  have hg : Function.Surjective g := by
    intro x
    obtain ⟨i,_,hi⟩ := mem_image.mp x.property
    exact ⟨i,Subtype.ext hi⟩
  exact ⟨_,f ∘ g,f.surjective.comp hg,fun i j ↦ by
    rw [Function.comp_apply,Function.comp_apply,f.injective.eq_iff,Subtype.ext_iff]⟩

private theorem anchor_joint (y : ℕ) (σ : Fin l → Fin m) (a : Fin m → ℕ) :
    anchorMean y (a ∘ σ) = jointMean y σ a := by
  let f (j : Fin (y+1)) (u : ℕ) :=
    ∏ i, truncated (primes y j.val) (20+j.val) (u+a (σ i))
  have hf (j u) : f j u = f j (u % period (primes y j.val)) :=
    prod_congr rfl fun _ _ ↦ truncated_period ..
  have he (u : ℕ) : ∏ i, test y 20 (u + (a ∘ σ) i) = ∏ j, f j u := by
    unfold test f
    rw [Finset.prod_comm,← Fin.prod_univ_eq_prod_range]
    rfl
  unfold anchorMean jointMean
  rw [← Fin.prod_univ_eq_prod_range]
  simp_rw [he]
  exact average_parts all_prime (prime_band_cover y) (prime_band_disjoint y) true f hf

private theorem sign_joint (σ : Fin l → Fin m) (a : Fin m → ℕ) :
    (∏ i, turnRe ((a ∘ σ) i)) = signedTerm (mult σ) a := by
  rw [← prod_fiberwise_of_maps_to (g := σ) (t := univ) (fun _ _ ↦ mem_univ _)]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [mult,← prod_const]
  exact prod_congr rfl fun j hj ↦ by rw [Function.comp_apply,(mem_filter.mp hj).2]

theorem sum_one_shape (y H : ℕ) (z : Fin l → ℕ) :
    ∃ m : ℕ, ∃ σ : Fin l → Fin m, Function.Surjective σ ∧
      (∑ a ∈ (assignments l H).filter (fun a ↦ shape a = shape z),
        (∏ i, turnRe (a i)) * anchorMean y a) = multiplicitySum y H σ := by
  obtain ⟨m,σ,hσ,he⟩ := index_shape z
  refine ⟨m,σ,hσ,?_⟩
  unfold multiplicitySum
  simp only [ite_mul,zero_mul]
  rw [← sum_filter]
  symm
  refine sum_bij (fun a _ ↦ a ∘ σ) ?_ ?_ ?_ ?_
  · intro a ha
    obtain ⟨ha,hi⟩ := mem_filter.mp ha
    refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun i ↦
      Fintype.mem_piFinset.mp ha (σ i)),(shape_eq ..).mpr fun i j ↦ ?_⟩
    exact hi.eq_iff.trans (he _ _).symm
  · intro a _ b _ hab
    funext i
    obtain ⟨j,rfl⟩ := hσ i
    exact congrFun hab j
  · intro a ha
    obtain ⟨ha,hx⟩ := mem_filter.mp ha
    choose f hf using hσ
    have hu (i j) : a i = a j ↔ σ i = σ j := ((shape_eq ..).mp hx i j).trans (he _ _)
    refine ⟨a ∘ f,mem_filter.mpr ⟨Fintype.mem_piFinset.mpr
      (fun i ↦ Fintype.mem_piFinset.mp ha (f i)),?_⟩,funext fun i ↦ (hu _ _).mpr (hf _)⟩
    intro i j hij
    exact (hf i).symm.trans (((hu _ _).mp hij).trans (hf j))
  intro a _
  rw [anchor_joint,sign_joint]

end RokickiConstant.MarkedMoments.Lag.Band.High
