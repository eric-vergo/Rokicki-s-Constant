/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.external.MixedSubspaceTargets
import research.MixedHeight
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Passing from proper rational subspaces to a finite list of equations -/

open Finset Filter Real
namespace RokickiConstant.MixedPower

private theorem containing_equation {s : Finset ℕ} (W : Submodule ℚ (s → ℚ))
    (hW : W ≠ ⊤) :
    ∃ b : ℕ → ℚ, (∃ j ∈ s, b j ≠ 0) ∧
      ∀ x : ℕ → ℤ, (fun j : s ↦ (x j : ℚ)) ∈ W → form s b x = 0 := by
  obtain ⟨f,hf,he⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top hW.lt_top inferInstance
  let e := Pi.basisFun ℚ s
  let b (i : ℕ) := if h : i ∈ s then f (e ⟨i,h⟩) else 0
  have hb (i : s) : b i.val = f (e i) := by simp [b, i.prop]
  refine ⟨b, ?_, ?_⟩
  · by_contra! h
    apply hf
    apply e.ext
    intro i
    rw [← hb, h _ i.prop]
    rfl
  · intro x hx
    let y (i : s) : ℚ := x i
    have hy : f y = 0 := by
      rw [← Submodule.mem_bot ℚ, ← he]
      exact ⟨y,hx,rfl⟩
    rw [← e.sum_repr y, map_sum] at hy
    have hz : (∑ i ∈ s, b i * (x i : ℚ)) = 0 := by
      rw [← sum_attach]
      simpa only [map_smul, smul_eq_mul, e, Pi.basisFun_repr, y, univ_eq_attach, hb,
        mul_comm] using hy
    unfold form
    exact_mod_cast hz

theorem oneFormSubspace_of_cover (hc : pivotCoverLaw) : oneFormSubspace := by
  intro S hs s i hi L hL hLi η hη hη'
  by_cases hn : 2 ≤ s.card
  · obtain ⟨T,hT,h⟩ := hc S hs s hn i hi L hL hLi η hη hη'
    choose! b hb hzero using fun W (hw : W ∈ T) ↦ containing_equation W (hT W hw)
    refine ⟨0,b '' (T : Set (Submodule ℚ (s → ℚ))),T.finite_toSet.image _,?_,?_⟩
    · rintro _ ⟨W,hW,rfl⟩
      exact hb W hW
    · intro x hx hm _ hu
      obtain ⟨W,hW,hw⟩ := h x hx hm hu
      exact ⟨b W,⟨W,hW,rfl⟩,hzero W hW x hw⟩
  obtain ⟨M,hM⟩ := eventually_atTop.mp ((tendsto_rpow_atTop hη).eventually_gt_atTop
    (1 / |L i|))
  have hcard := card_pos.mpr (show s.Nonempty from ⟨i,hi⟩)
  obtain ⟨j,hj⟩ := card_eq_one.mp (show s.card = 1 by omega)
  have hij : i = j := by simpa [hj] using hi
  subst j
  subst s
  refine ⟨M,∅,Set.finite_empty,by simp,?_⟩
  intro x hx _ hm hu
  rw [sum_singleton, prod_singleton, abs_mul] at hu
  have hpos : 0 < |(x i : ℝ)| := abs_pos.mpr (by exact_mod_cast hx i (mem_singleton_self _))
  have hl := abs_pos.mpr hLi
  have ho : (1:ℝ) ≤ outside S (x i) := by exact_mod_cast outside_pos S (x i)
  have ht := (le_mul_of_one_le_right (by positivity) ho).trans hu
  rw [rpow_sub hpos, rpow_one, le_div_iff₀ (by positivity)] at ht
  have hh := (div_lt_iff₀ hl).mp (hM _ hm)
  exfalso
  linarith only [ht, mul_lt_mul_of_pos_right hh hpos]

end RokickiConstant.MixedPower

#print axioms RokickiConstant.MixedPower.oneFormSubspace_of_cover
