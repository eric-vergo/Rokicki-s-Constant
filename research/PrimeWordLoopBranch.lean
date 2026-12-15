/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeWordLoopCut
import research.PrimeWordLoopExcursion

/-! # The first disagreement and the unique branching state -/

open Finset
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Words.Loops

variable {z : ℕ → Fin 2} {I : Finset ℕ} {j : ℕ} {A C : Walk z I j}

private theorem split_state (e : A.state 0 = C.state 0) (hp : 0 < A.total)
    (hq : C.total < 0) :
    ∃ i, A.state i = C.state i ∧
      word z (j+1) (A.atStep i) ≠ word z (j+1) (C.atStep i) := by
  have h : ∃ i, word z (j+1) (A.atStep i) ≠ word z (j+1) (C.atStep i) := by
    by_contra! hh
    have h₀ := Walk.compare hp hq (a := 0) (b := 0) (s := 0) (by
      intro r _
      have he : valDigit z (A.atStep r) = valDigit z (C.atStep r) := by
        simpa only [word,valDigit,Fin.val_zero,Nat.add_zero] using
          congrArg Fin.val (congrFun (hh r) 0)
      simp only [zero_add,Walk.value,weight,he])
    have := A.pos
    norm_num at h₀
    omega
  refine ⟨Nat.find h,?_,Nat.find_spec h⟩
  cases hi : Nat.find h with
  | zero => exact e
  | succ i => exact Walk.next (not_not.mp (Nat.find_min h (show i < Nat.find h by omega)))

noncomputable def count (z : ℕ → Fin 2) (I : Finset ℕ) (j : ℕ) := (I.image (word z j)).card

/-- Delete one of two different extensions of a common word. The remaining
extensions still cover all shorter words. Equality in the growth bound
then forces uniqueness away from the chosen word. -/
private theorem delete_extension {x y : ℕ} (hx : x ∈ I) (hy : y ∈ I)
    (e : word z j x = word z j y)
    (hne : word z (j+1) x ≠ word z (j+1) y) :
    count z I j < count z I (j+1) ∧
      (count z I (j+1) ≤ count z I j + 1 → uniqueAway z I j (word z j x)) := by
  let f : Block (j+1) → Block j := fun w i ↦ w i.castSucc
  let T := (I.image (word z (j+1))).erase (word z (j+1) x)
  have he : T.image f = I.image (word z j) := by
    ext w
    constructor
    · intro hw
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
      obtain ⟨i,hi,rfl⟩ := mem_image.mp (mem_erase.mp hz).2
      exact mem_image_of_mem _ hi
    · intro hw
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
      by_cases h : word z (j+1) i = word z (j+1) x
      · exact mem_image.mpr ⟨word z (j+1) y,mem_erase.mpr
          ⟨hne.symm,mem_image_of_mem _ hy⟩,e.symm.trans (congrArg f h.symm)⟩
      · exact mem_image.mpr ⟨_,mem_erase.mpr ⟨h,mem_image_of_mem _ hi⟩,rfl⟩
  have ht : T.card + 1 = count z I (j+1) :=
    card_erase_add_one (mem_image_of_mem _ hx)
  have hu : count z I j ≤ T.card := by unfold count; rw [← he]; exact card_image_le
  refine ⟨by omega,fun hl ↦ ?_⟩
  have hinj : Set.InjOn f T := card_image_iff.mp (by rw [he]; change count z I j = _; omega)
  intro u hu v hv eu ne
  exact hinj (mem_erase.mpr ⟨fun h ↦ ne (congrArg f h),mem_image_of_mem _ hu⟩)
    (mem_erase.mpr ⟨fun h ↦ ne (eu.trans (congrArg f h)),mem_image_of_mem _ hv⟩) eu

theorem sharp_growth (e : A.state 0 = C.state 0) (hp : 0 < A.total) (hq : C.total < 0) :
    count z I j < count z I (j+1) ∧
      (0 < j → count z I (j+1) ≤ count z I j + 1 → ∀ s : ℕ, count z I j ≤ j+s → 2*j < s^2) := by
  obtain ⟨i,hi,hne⟩ := split_state e hp hq
  obtain ⟨hl,hu⟩ := delete_extension (A.valid i) (C.valid i) hi hne
  refine ⟨hl,fun hj hc s hs ↦ ?_⟩
  obtain ⟨U,hU,pu⟩ := A.extract i 1 (by simpa using hp)
  obtain ⟨V,hV,pv⟩ := C.extract i (-1) (by simpa using hq)
  rw [← hi] at hV
  exact sharpExcursionLaw_proof z I j s hj hs (A.state i) (hu hc) U V hU hV
    (by simpa using pu) (by simpa using pv)

theorem growth (e : A.state 0 = C.state 0) (hp : 0 < A.total) (hq : C.total < 0) :
    count z I j < count z I (j+1) ∧
      (0 < j → count z I (j+1) ≤ count z I j + 1 → ∀ s : ℕ, count z I j ≤ j+s → j < 2*s^2) := by
  obtain ⟨hl,hu⟩ := sharp_growth e hp hq
  exact ⟨hl,fun hj hc s hs ↦ by have := hu hj hc s hs; omega⟩

end RokickiConstant.MarkedMoments.Lag.Words.Loops

#print axioms RokickiConstant.MarkedMoments.Lag.Words.Loops.growth
#print axioms RokickiConstant.MarkedMoments.Lag.Words.Loops.sharp_growth
