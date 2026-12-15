/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeWordInherit

/-! # The total cost of marking first visits in good runs -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Words
open Switch Template

variable {n k : ℕ} {S : Finset (Fin k → Fin 2)}

private theorem missing (n k : ℕ) (S : Finset (Fin k → Fin 2)) :
    (Ico n (2*n) \ good n k S).card ≤ (bad n k S).card + k := by
  let r := 2*n+1-k
  have hsub : Ico n (2*n) \ good n k S ⊆ bad n k S ∪ Ico r (2*n) := by
    intro i hi
    obtain ⟨hi,hg⟩ := mem_sdiff.mp hi
    rw [mem_Ico] at hi
    by_cases hu : r ≤ i
    · exact mem_union_right _ (mem_Ico.mpr ⟨hu,hi.2⟩)
    have hs : i ∈ starts n k := mem_Ico.mpr ⟨hi.1,lt_of_not_ge hu⟩
    exact mem_union_left _ (mem_insert_of_mem (mem_filter.mpr
      ⟨hs,fun h ↦ hg (mem_filter.mpr ⟨hs,h⟩)⟩))
  refine (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add le_rfl ?_))
  rw [Nat.card_Ico]
  unfold r
  omega

theorem visits_card (hk : 0 < k) {E : ℝ} (he : ∀ i ≤ 3*n, |Switch.lead i| ≤ E) :
    (visits n k S).card ≤ (bad n k S).card + k +
      ((boundary (bad n k S)).card + 1) * (S.card * (2*⌊E⌋₊+1)) := by
  let B := bad n k S
  let H := Icc (-(⌊E⌋₊:ℤ)) ⌊E⌋₊
  let D := range ((boundary B).card + 1) ×ˢ (S ×ˢ H)
  have hc : (firsts (good n k S) (state n k S)).card ≤ D.card := by
    apply card_le_card_of_injOn (state n k S) _ (firsts_inj _ _)
    intro i hi
    obtain ⟨hs,hw⟩ := mem_filter.mp (mem_filter.mp hi).1
    rw [starts,mem_Ico] at hs
    exact mem_product.mpr ⟨mem_range.mpr
      (Nat.lt_succ_of_le (card_filter_le (boundary B) (fun x ↦ x < i))),
      mem_product.mpr ⟨hw,height_bound (he i (by omega))⟩⟩
  have hH : H.card = 2*⌊E⌋₊+1 := by unfold H; rw [Int.card_Icc]; omega
  unfold D at hc
  rw [card_product,card_range,card_product,hH] at hc
  exact (card_union_le _ _).trans (Nat.add_le_add (missing n k S) hc)

theorem visit_budget (hn : ¬ oppositeIn n k S) (hs : S.card ≤ 2*k) :
    ∃ f, budget n k 0 f ∧ ∑ i ∈ Ico n (2*n), f i ≤ ((visits n k S).card:ℝ) := by
  let M := visits n k S
  let f (i : ℕ) : ℝ := if i ∈ M then 1 else 0
  have hf (a b : ℕ) : ∑ i ∈ Ico a b, f i = (#{i ∈ Ico a b | i ∈ M}:ℝ) := by
    simp only [f,sum_boole]
  refine ⟨f,⟨by simp,fun i ↦ by unfold f; split <;> norm_num,?_⟩,?_⟩
  · intro a b ha hab hb
    simp only [sub_zero,hf,sum_Ico_eq_sub _ hab]
    refine (visit_span hn ha hab hb).trans (add_le_add_left ?_ _)
    exact_mod_cast (show S.card ≤ 4*k by omega)
  rw [hf]
  exact Nat.cast_le.mpr (card_le_card (fun i hi ↦ (mem_filter.mp hi).2))

end RokickiConstant.MarkedMoments.Lag.Words
