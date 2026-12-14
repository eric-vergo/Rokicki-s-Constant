/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.external.MixedLocalTargets
import research.external.MixedNorm
import research.external.MixedForms
import TauCeti.LinearAlgebra.Dual.Lemmas

/-! # Using the real embedding at infinity and projections at finite places -/

open NumberField Finset Module
open TauCeti.NumberField (exists_extend_absoluteValue_linearMap_proj)
namespace RokickiConstant.MixedPower

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
  {F : IntermediateField ℚ ℝ} [NumberField F]
  {w : AbsoluteValue ℚ ℝ → AbsoluteValue F ℝ}
  {B : AbsoluteValue ℚ ℝ → ι → Dual F (ι → F)}

private theorem local_product {c : ι → F} {L : ι → ℝ} {i : ι} (hc : ∀ j, (c j : ℝ) = L j)
    (hr : ∀ v : InfinitePlace ℚ, w v.val = realPlace F ∧ B v.val = pivotFamily F c i)
    (hf : ∀ v : FinitePlace ℚ, (w v.val).LiesOver v.val ∧ B v.val = LinearMap.proj)
    (V : Finset (FinitePlace ℚ)) (x : ι → ℤ) (hm : ∀ j, |(x j : ℝ)| ≤ |(x i : ℝ)|) :
    approxProd univ V w B (fun j ↦ (x j : ℚ)) =
      (∏ j, (if j = i then |∑ k, L k * x k| else |(x j : ℝ)|) / |(x i : ℝ)|) *
        (∏ v ∈ V, ∏ j, v (x j : ℚ) / finiteMax x v) := by
  unfold approxProd
  congr 1
  · rw [Fintype.prod_unique, (hr _).1, (hr _).2]
    have hreal : (default : InfinitePlace ℚ).mult = 1 := Rat.isReal_infinitePlace.mult_eq_one
    rw [hreal, pow_one]
    have hv (j : ι) : (default : InfinitePlace ℚ) (x j : ℚ) = |(x j : ℝ)| := by
      simp [Int.norm_eq_abs]
    simp only [hv, max_pivot hm, pivot_apply F hc]
  · refine prod_congr rfl fun v _ ↦ prod_congr rfl fun j _ ↦ ?_
    have := (hf v).1
    rw [(hf v).2, LinearMap.proj_apply, AbsoluteValue.LiesOver.apply_algebraMap v.val]
    rfl

theorem pivotCover_of_rationalPlace (h : rationalPlaceLaw) : pivotCoverLaw := by
  classical
  intro S hs s hn i hi L hL hLi η hη _hη'
  have : Nontrivial s := Fintype.one_lt_card_iff_nontrivial.mp (by simpa using (show 1 < s.card by omega))
  let i₀ : s := ⟨i,hi⟩
  obtain ⟨V,hV⟩ := stripPlacesLaw_proof S hs
  obtain ⟨F,hF,c,hc⟩ := coefficient_field (fun j : s ↦ L j) (fun j ↦ hL _ j.prop)
  have : NumberField F := hF
  have hci : c i₀ ≠ 0 := by
    intro he
    apply hLi
    change L i₀ = 0
    rw [← hc, he]
    rfl
  obtain ⟨w,B,hr,_,_,hf⟩ := exists_extend_absoluteValue_linearMap_proj
    (univ : Finset (InfinitePlace ℚ)) ∅ (fun _ ↦ realPlace F) (fun _ ↦ pivotFamily F c i₀)
  have hr' (v : InfinitePlace ℚ) := hr v (mem_univ _)
  have hf' (v : FinitePlace ℚ) := hf v (notMem_empty _)
  have hp := Module.Dual.linearIndependent_proj F s
  obtain ⟨T,hT,ht⟩ := h s F V w B
    (fun v ↦ (hr' v).1.symm ▸ realPlace_over F v)
    (fun v _ ↦ (hf' v).1)
    (fun v ↦ (hr' v).2.symm ▸ pivot_independent F hci hp)
    (fun v _ ↦ (hf' v).2.symm ▸ hp) η hη
  refine ⟨T,hT,fun x hx hm hu ↦ ht _ ?_ ?_⟩
  · intro he
    have hxi : (x i : ℚ) = 0 := congrFun he i₀
    exact hx i hi (by exact_mod_cast hxi)
  · have hm' (j : s) : |(x j : ℝ)| ≤ |(x i₀ : ℝ)| := hm _ j.prop
    rw [local_product hc hr' hf' V (fun j : s ↦ x j) hm']
    apply normalized_product (fun j : s ↦ hx j j.prop) hm' hV hη
    rw [← sum_attach, ← prod_attach] at hu
    exact hu

end RokickiConstant.MixedPower

#print axioms RokickiConstant.MixedPower.pivotCover_of_rationalPlace
