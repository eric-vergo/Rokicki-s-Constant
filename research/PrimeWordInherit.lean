/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeWordVisit

/-! # Each allowed word can inherit at most one unmarked height -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Words
open Switch Template

variable {n k a b : ℕ} {S : Finset (Fin k → Fin 2)}

private theorem inherit_occurrence (ha : n ≤ a) (hb : b ≤ 2*n)
    {i : ℕ} (hi : i ∈ firsts (Ico a b) height \ visits n k S) :
    i ∈ good n k S ∧ a ≤ i ∧ ∃ x ∈ good n k S, x < a ∧ state n k S x = state n k S i := by
  obtain ⟨hf,hu⟩ := mem_sdiff.mp hi
  obtain ⟨hm,hh⟩ := mem_filter.mp hf
  rw [mem_Ico] at hm
  rw [visits,mem_union,not_or] at hu
  have hg : i ∈ good n k S := by
    by_contra h
    exact hu.1 (mem_sdiff.mpr ⟨mem_Ico.mpr (by omega),h⟩)
  refine ⟨hg,hm.1,?_⟩
  by_contra! hn
  apply hu.2
  refine mem_filter.mpr ⟨hg,fun j hj hl e ↦ ?_⟩
  have hj' : a ≤ j := le_of_not_gt fun h ↦ hn j hj h e
  exact hh j (mem_Ico.mpr (by omega)) hl (congrArg (fun p ↦ p.2.2) e)

private theorem inherited_le (hn : ¬ oppositeIn n k S) (ha : n ≤ a) (hb : b ≤ 2*n)
    {i j : ℕ} (hi : i ∈ firsts (Ico a b) height \ visits n k S)
    (hj : j ∈ firsts (Ico a b) height \ visits n k S)
    (he : primeBlock k i = primeBlock k j) : height j ≤ height i := by
  obtain ⟨hi',hai,x,hx,hxa,hxi⟩ := inherit_occurrence ha hb hi
  obtain ⟨hj',haj,y,hy,hya,hyj⟩ := inherit_occurrence ha hb hj
  simp only [state,Prod.mk.injEq] at hxi hyj
  have hm := tag_mono (bad n k S)
  have hxj : tag (bad n k S) x = tag (bad n k S) j :=
    le_antisymm (hm (by omega)) (hyj.1.symm.le.trans ((hm (by omega)).trans hxi.1.symm.le))
  have hyi : tag (bad n k S) y = tag (bad n k S) i := by rw [hyj.1,← hxj,hxi.1]
  by_contra! hh
  have hh' : Switch.lead i < Switch.lead j := by
    rw [← height_real,← height_real]
    exact_mod_cast hh
  have hx' := mem_Ico.mp (mem_filter.mp hx).1
  have hy' := mem_Ico.mp (mem_filter.mp hy).1
  have hi'' := mem_Ico.mp (mem_filter.mp hi').1
  have hj'' := mem_Ico.mp (mem_filter.mp hj').1
  apply hn
  refine ⟨x,j,y,i,hx'.1,by omega,hy'.1,by omega,by omega,by omega,hxi.2.1.trans he,
    (hxi.2.1.trans he).trans hyj.2.1.symm,hyj.2.1.trans he.symm,
    same_run hx hj' hxj,same_run hy hi' hyi,?_,?_⟩
  · rwa [← height_real,hxi.2.2,height_real]
  · rwa [← height_real y,hyj.2.2,height_real]

theorem visit_span (hn : ¬ oppositeIn n k S) (ha : n ≤ a) (hab : a ≤ b) (hb : b ≤ 2*n) :
    |Switch.lead b - Switch.lead a| ≤
      (S.card:ℝ) + (#{i ∈ Ico a b | i ∈ visits n k S}:ℝ) := by
  let F := firsts (Ico a b) height
  let M := visits n k S
  have hu : (F \ M).card ≤ S.card := by
    refine card_le_card_of_injOn (primeBlock k) ?_ ?_
    · intro i hi
      exact (mem_filter.mp (inherit_occurrence ha hb hi).1).2
    intro i hi j hj he
    exact firsts_inj _ height (mem_sdiff.mp hi).1 (mem_sdiff.mp hj).1 (le_antisymm
      (inherited_le hn ha hb hj hi he.symm) (inherited_le hn ha hb hi hj he))
  have hc : F ⊆ (F \ M) ∪ (Ico a b).filter (· ∈ M) := by
    intro i hi
    by_cases hm : i ∈ M
    · exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp hi).1,hm⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hi,hm⟩)
  refine (height_span hab).trans ?_
  rw [image_firsts,card_image_iff.mpr (firsts_inj _ _),← Nat.cast_add]
  exact Nat.cast_le.mpr ((card_le_card hc).trans
    ((card_union_le _ _).trans (Nat.add_le_add hu le_rfl)))

end RokickiConstant.MarkedMoments.Lag.Words
