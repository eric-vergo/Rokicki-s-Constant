/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagTensorTargets

/-! # Counting assignments on a selected set of edges -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Band

namespace TensorSpace
variable {E : Type} [Fintype E]

noncomputable def space (q : E → ℕ) (S : Finset E) : Finset (E → ℕ) :=
  Fintype.piFinset (fun e ↦ if e ∈ S then range (q e) else {0})

theorem mem_space {q : E → ℕ} {S : Finset E} {r : E → ℕ} :
    r ∈ space q S ↔ (∀ e ∈ S, r e < q e) ∧ (∀ e ∉ S, r e = 0) := by
  rw [space,Fintype.mem_piFinset]
  constructor
  · intro h
    exact ⟨fun e he ↦ by simpa [he] using h e,fun e he ↦ by simpa [he] using h e⟩
  intro h e
  by_cases he : e ∈ S
  · simpa [he] using h.1 e he
  simp [he,h.2 e he]

theorem space_empty (q : E → ℕ) : space q ∅ = {0} := by
  ext r
  simp [mem_space,funext_iff]

theorem split (q : E → ℕ) {S : Finset E} {e : E} (he : e ∉ S) (f : (E → ℕ) → ℝ) :
    ∑ r ∈ space q (insert e S), f r =
      ∑ r ∈ space q S, ∑ i ∈ range (q e), f (Function.update r e i) := by
  rw [← sum_product']
  symm
  refine sum_bij (fun p _ ↦ Function.update p.1 e p.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · rintro ⟨r,i⟩ hp
    obtain ⟨hr,hi⟩ := mem_product.mp hp
    obtain ⟨h₁,h₂⟩ := mem_space.mp hr
    refine mem_space.mpr ⟨?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with h|h
      · subst j; simpa using mem_range.mp hi
      simp [Function.update_of_ne (show j ≠ e by rintro rfl; exact he h),h₁ _ h]
    intro j hj
    rw [mem_insert,not_or] at hj
    simpa [Function.update_of_ne hj.1] using h₂ _ hj.2
  · rintro ⟨r,i⟩ hr ⟨s,j⟩ hs h
    have hu := (mem_space.mp (mem_product.mp hr).1).2 e he
    have hv := (mem_space.mp (mem_product.mp hs).1).2 e he
    refine Prod.ext (funext fun k ↦ ?_) (by simpa using congrFun h e)
    by_cases hk : k = e
    · subst k; exact hu.trans hv.symm
    simpa [hk] using congrFun h k
  intro r hr
  obtain ⟨h₁,h₂⟩ := mem_space.mp hr
  refine ⟨(Function.update r e 0,r e),mem_product.mpr ⟨mem_space.mpr ⟨?_,?_⟩,
    mem_range.mpr (h₁ _ (mem_insert_self ..))⟩,by simp⟩
  · intro j hj
    simpa [show j ≠ e by rintro rfl; exact he hj] using h₁ j (mem_insert_of_mem hj)
  intro j hj
  by_cases h : j = e
  · simp [h]
  simp [h,h₂ _ (by simp [h,hj] : j ∉ insert e S)]

noncomputable def pack (S : Finset E) {q : E → ℕ} (s : ∀ e : ↥S, Fin (q e.val)) (i : E) : ℕ :=
  if hi : i ∈ S then (s ⟨i,hi⟩).val else 0

theorem packed (q : E → ℕ) (S : Finset E) (f : (E → ℕ) → ℝ) :
    ∑ r ∈ space q S, f r = ∑ s : ∀ e : ↥S, Fin (q e.val), f (pack S (q := q) s) := by
  symm
  refine sum_bij (fun s _ ↦ pack S (q := q) s) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro s _
    refine mem_space.mpr ⟨fun e he ↦ ?_,fun e he ↦ by simp [pack,he]⟩
    simp [pack,he]
  · intro s _ r _ h
    funext e
    exact Fin.ext (by simpa [pack,e.property] using congrFun h e.val)
  intro r hr
  have h := mem_space.mp hr
  refine ⟨fun e ↦ ⟨r e.val,h.1 _ e.property⟩,mem_univ _,funext fun i ↦ ?_⟩
  by_cases hi : i ∈ S
  · simp [pack,hi]
  simp [pack,hi,h.2 _ hi]

end TensorSpace

end RokickiConstant.MarkedMoments.Lag.Band
