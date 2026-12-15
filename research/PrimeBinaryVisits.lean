/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeBinaryHeight

/-! # Charge first visits, with one inherited height per allowed word -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Binary
open Words.Loops

private noncomputable def firsts {α : Type} [DecidableEq α] (I : Finset ℕ) (f : ℕ → α) :=
  I.filter fun i ↦ ∀ j ∈ I, j < i → f j ≠ f i

private theorem firsts_inj {α : Type} [DecidableEq α] (I : Finset ℕ) (f : ℕ → α) :
    Set.InjOn f (firsts I f) := by
  intro i hi j hj he
  obtain ⟨hi,hi'⟩ := mem_filter.mp hi
  obtain ⟨hj,hj'⟩ := mem_filter.mp hj
  exact le_antisymm (le_of_not_gt fun h ↦ hi' j hj h he.symm) (le_of_not_gt fun h ↦ hj' i hi h he)

private theorem image_firsts {α : Type} [DecidableEq α] (I : Finset ℕ) (f : ℕ → α) :
    I.image f = (firsts I f).image f := by
  refine Subset.antisymm ?_ (image_mono f (filter_subset _ _))
  intro w hw
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
  let J := I.filter fun j ↦ f j = f i
  have hn : J.Nonempty := ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩
  obtain ⟨hx,he⟩ := mem_filter.mp (J.min'_mem hn)
  refine mem_image.mpr ⟨_,mem_filter.mpr ⟨hx,?_⟩,he⟩
  intro j hj hlt h
  exact hlt.not_ge (J.min'_le _ (mem_filter.mpr ⟨hj,h.trans he⟩))

noncomputable def state (z : ℕ → Fin 2) (n k : ℕ) (S : Finset (Block k)) (i : ℕ) :=
  (run z n k S i,word z k i,height z i)

noncomputable def visits (z : ℕ → Fin 2) (n k : ℕ) (S : Finset (Block k)) :=
  (Ico n (2*n) \ good z n k S) ∪ firsts (good z n k S) (state z n k S)

variable {z : ℕ → Fin 2} {n k t a b : ℕ} {S : Finset (Block k)}

theorem visits_card (hk : 0 < k) {E : ℝ} (he : ∀ i ≤ 3*n, |lead z i| ≤ E) :
    (visits z n k S).card ≤ (omitted z n k S).card + k +
      ((exits z n k S).card + 1) * (S.card * (2*⌊E⌋₊+1)) := by
  let H := Icc (-(⌊E⌋₊:ℤ)) ⌊E⌋₊
  let D := range ((exits z n k S).card + 1) ×ˢ (S ×ˢ H)
  have hc : (firsts (good z n k S) (state z n k S)).card ≤ D.card := by
    apply card_le_card_of_injOn (state z n k S) _ (firsts_inj _ _)
    intro i hi
    obtain ⟨hs,hw⟩ := mem_filter.mp (mem_filter.mp hi).1
    rw [starts,mem_Ico] at hs
    exact mem_product.mpr ⟨mem_range.mpr
      (Nat.lt_succ_of_le (card_filter_le (exits z n k S) (fun x ↦ x ≤ i))),
      mem_product.mpr ⟨hw,height_bound (he i (by omega))⟩⟩
  have hH : H.card = 2*⌊E⌋₊+1 := by unfold H; rw [Int.card_Icc]; omega
  unfold D at hc
  rw [card_product,card_range,card_product,hH] at hc
  exact (card_union_le _ _).trans (Nat.add_le_add missing hc)

private theorem inherit_occurrence (ha : n ≤ a) (hb : b ≤ 2*n)
    {i : ℕ} (hi : i ∈ firsts (Ico a b) (height z) \ visits z n k S) :
    i ∈ good z n k S ∧ a ≤ i ∧
      ∃ x ∈ good z n k S, x < a ∧ state z n k S x = state z n k S i := by
  obtain ⟨hf,hu⟩ := mem_sdiff.mp hi
  obtain ⟨hm,hh⟩ := mem_filter.mp hf
  rw [mem_Ico] at hm
  rw [visits,mem_union,not_or] at hu
  have hg : i ∈ good z n k S := by
    by_contra h
    exact hu.1 (mem_sdiff.mpr ⟨mem_Ico.mpr (by omega),h⟩)
  refine ⟨hg,hm.1,?_⟩
  by_contra! hn
  apply hu.2
  refine mem_filter.mpr ⟨hg,fun j hj hl e ↦ ?_⟩
  have hj' : a ≤ j := le_of_not_gt fun h ↦ hn j hj h e
  exact hh j (mem_Ico.mpr (by omega)) hl (congrArg (fun p ↦ p.2.2) e)

private theorem inherited_le (ht : t^2+1 < 2*k) (hs : S.card ≤ k+t) (ha : n ≤ a) (hb : b ≤ 2*n)
    {i j : ℕ} (hi : i ∈ firsts (Ico a b) (height z) \ visits z n k S)
    (hj : j ∈ firsts (Ico a b) (height z) \ visits z n k S)
    (he : word z k i = word z k j) : height z j ≤ height z i := by
  obtain ⟨hi',hai,x,hx,hxa,hxi⟩ := inherit_occurrence ha hb hi
  obtain ⟨hj',haj,y,hy,hya,hyj⟩ := inherit_occurrence ha hb hj
  simp only [state,Prod.mk.injEq] at hxi hyj
  have hm := run_mono (z := z) (n := n) (S := S)
  have hxj : run z n k S x = run z n k S j :=
    le_antisymm (hm (by omega)) (hyj.1.symm.le.trans ((hm (by omega)).trans hxi.1.symm.le))
  have hyi : run z n k S y = run z n k S i := by rw [hyj.1,← hxj,hxi.1]
  exact no_cross ht hs hxi.2.1 hyj.2.1 he (same_run hx hj' hxj) (same_run hy hi' hyi)
    (by omega) (by omega) hxi.2.2 hyj.2.2

theorem visit_budget (ht : t^2+1 < 2*k) (hs : S.card ≤ k+t) (htk : t ≤ k) :
    ∃ f, budget z n k f ∧ ∑ i ∈ Ico n (2*n), f i ≤ ((visits z n k S).card:ℝ) := by
  let M := visits z n k S
  let f (i : ℕ) : ℝ := if i ∈ M then 1 else 0
  have hf (a b : ℕ) : ∑ i ∈ Ico a b, f i = (#{i ∈ Ico a b | i ∈ M}:ℝ) := by
    simp only [f,sum_boole]
  refine ⟨f,⟨fun i ↦ by unfold f; split <;> norm_num,?_⟩,?_⟩
  · intro a b ha hab hb
    let F := firsts (Ico a b) (height z)
    have hu : (F \ M).card ≤ S.card := by
      refine card_le_card_of_injOn (word z k) ?_ ?_
      · intro i hi
        exact (mem_filter.mp (inherit_occurrence ha hb hi).1).2
      intro i hi j hj he
      exact firsts_inj _ (height z) (mem_sdiff.mp hi).1 (mem_sdiff.mp hj).1 (le_antisymm
        (inherited_le ht hs ha hb hj hi he.symm) (inherited_le ht hs ha hb hi hj he))
    have hc : F ⊆ (F \ M) ∪ (Ico a b).filter (· ∈ M) := by
      intro i hi
      by_cases hm : i ∈ M
      · exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp hi).1,hm⟩)
      exact mem_union_left _ (mem_sdiff.mpr ⟨hi,hm⟩)
    rw [hf,sum_Ico_eq_sub _ hab]
    refine (height_span (z := z) hab).trans ?_
    rw [image_firsts,card_image_iff.mpr (firsts_inj _ _)]
    have h₁ := (card_le_card hc).trans ((card_union_le _ _).trans (Nat.add_le_add hu le_rfl))
    have h₂ : F.card ≤ 4*k + #{i ∈ Ico a b | i ∈ M} := by omega
    exact_mod_cast h₂
  rw [hf]
  exact Nat.cast_le.mpr (card_le_card (fun i hi ↦ (mem_filter.mp hi).2))

end RokickiConstant.MarkedMoments.Lag.Binary
