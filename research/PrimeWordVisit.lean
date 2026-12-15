/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeWordHeight
import research.PrimeWordSeed

/-! # Run labels and first visits to words at fixed heights -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Words
open Switch Template

noncomputable def firsts {α : Type} [DecidableEq α] (I : Finset ℕ) (f : ℕ → α) :=
  I.filter fun i ↦ ∀ j ∈ I, j < i → f j ≠ f i

theorem firsts_inj {α : Type} [DecidableEq α] (I : Finset ℕ) (f : ℕ → α) :
    Set.InjOn f (firsts I f) := by
  intro i hi j hj he
  obtain ⟨hi,hi'⟩ := mem_filter.mp hi
  obtain ⟨hj,hj'⟩ := mem_filter.mp hj
  exact le_antisymm (le_of_not_gt fun h ↦ hi' j hj h he.symm) (le_of_not_gt fun h ↦ hj' i hi h he)

theorem image_firsts {α : Type} [DecidableEq α] (I : Finset ℕ) (f : ℕ → α) :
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

noncomputable def tag (B : Finset ℕ) (i : ℕ) := #{x ∈ boundary B | x < i}

theorem tag_mono (B : Finset ℕ) : Monotone (tag B) := by
  intro i j hij
  apply card_le_card
  intro x hx
  obtain ⟨hm,hl⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hm,lt_of_lt_of_le hl hij⟩

private theorem tag_lt {B : Finset ℕ} {i j x : ℕ}
    (hx : x ∈ boundary B) (hi : i ≤ x) (hj : x < j) : tag B i < tag B j := by
  refine card_lt_card ⟨?_,?_⟩
  · intro y hy
    obtain ⟨hm,hl⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hm,by omega⟩
  intro h
  exact hi.not_gt (mem_filter.mp (h (mem_filter.mpr ⟨hx,hj⟩))).2

variable {n k : ℕ} {S : Finset (Fin k → Fin 2)}

theorem same_run {i j : ℕ} (hi : i ∈ good n k S) (hj : j ∈ good n k S)
    (h : tag (bad n k S) i = tag (bad n k S) j) :
    ∀ x ∈ Icc i j, primeBlock k x ∈ S := by
  obtain ⟨hi,hw⟩ := mem_filter.mp hi
  have hj' := (mem_filter.mp hj).1
  rw [starts,mem_Ico] at hi hj'
  intro x hx
  rw [mem_Icc] at hx
  obtain ⟨hix,hxj⟩ := hx
  induction x, hix using Nat.le_induction with
  | base => exact hw
  | succ x hix ih =>
    rcases hxj.eq_or_lt with rfl|hlt
    · exact (mem_filter.mp hj).2
    by_contra hn
    have hb : x+1 ∈ bad n k S :=
      mem_insert_of_mem (mem_filter.mpr ⟨mem_Ico.mpr (by omega),hn⟩)
    have hu : x ∉ bad n k S := by
      intro hx
      rcases mem_insert.mp hx with h'|h'
      · omega
      · exact (mem_filter.mp h').2 (ih (by omega))
    have he : x+1 ∈ boundary (bad n k S) := mem_filter.mpr ⟨hb,Or.inl (by simpa)⟩
    exact h.not_lt (tag_lt he (by omega) hlt)

noncomputable def state (n k : ℕ) (S : Finset (Fin k → Fin 2)) (i : ℕ) :=
  (tag (bad n k S) i,primeBlock k i,height i)

noncomputable def visits (n k : ℕ) (S : Finset (Fin k → Fin 2)) :=
  (Ico n (2*n) \ good n k S) ∪ firsts (good n k S) (state n k S)

end RokickiConstant.MarkedMoments.Lag.Words
