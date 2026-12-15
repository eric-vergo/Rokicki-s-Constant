/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeWordSlopeExcursion

/-! # Prefix growth from rationally centered walks -/

open Finset
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Words.Loops

/-- A collision in a finite image costs a point. If it costs just one,
the map is injective after removing either member of the pair. -/
theorem eraseCollision {α β : Type*} [DecidableEq α] [DecidableEq β] {S : Finset α} {x y : α} {f : α → β}
    (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) (he : f x = f y) :
    (S.image f).card < S.card ∧
      (S.card ≤ (S.image f).card + 1 → Set.InjOn f (S.erase x)) := by
  have h : (S.erase x).image f = S.image f := by
    apply Subset.antisymm (image_mono f (erase_subset _ _))
    intro w hw
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
    by_cases e : i = x
    · exact mem_image.mpr ⟨y,mem_erase.mpr ⟨hne.symm,hy⟩,by rw [e,he]⟩
    · exact mem_image_of_mem _ (mem_erase.mpr ⟨e,hi⟩)
  rw [← h, ← card_erase_add_one hx]
  have hl := card_image_le (s := S.erase x) (f := f)
  exact ⟨by omega,fun hle ↦ card_image_iff.mp (by omega)⟩

variable {z : ℕ → Fin 2} {I : Finset ℕ} {j : ℕ} {A C : Walk z I j} {a m : ℕ}

theorem slopeSplit (e : A.state 0 = C.state 0) (hp : 0 < A.score a m)
    (hq : C.score a m < 0) :
    ∃ i, A.state i = C.state i ∧
      word z (j+1) (A.atStep i) ≠ word z (j+1) (C.atStep i) := by
  have h : ∃ i, word z (j+1) (A.atStep i) ≠ word z (j+1) (C.atStep i) := by
    by_contra! hh
    apply Nat.lt_irrefl 0
    refine (Walk.slopeCompare hp hq (x := 0) (y := 0) (s := 0) ?_).1
    intro r _
    have he : valDigit z (A.atStep r) = valDigit z (C.atStep r) := by
      simpa only [word,valDigit,Fin.val_zero,Nat.add_zero] using
        congrArg Fin.val (congrFun (hh r) 0)
    simp only [zero_add,Walk.value,weight,he]
  refine ⟨Nat.find h,?_,Nat.find_spec h⟩
  cases hi : Nat.find h with
  | zero => exact e
  | succ i => exact Walk.next (not_not.mp (Nat.find_min h (show i < Nat.find h by omega)))

theorem floorSlopeGrowth (hm : 2 ≤ m) (e : A.state 0 = C.state 0)
    (hp : 0 < A.score a m) (hq : C.score a m < 0) :
    count z I j < count z I (j+1) ∧
      (0 < j → count z I (j+1) ≤ count z I j + 1 →
        ∀ s : ℕ, count z I j ≤ j+s → j+1+s ≤ m*cornerCount s) := by
  obtain ⟨i,hi,hne⟩ := slopeSplit e hp hq
  let f : Block (j+1) → Block j := fun w l ↦ w l.castSucc
  obtain ⟨hl,hu⟩ := eraseCollision (f := f)
    (mem_image_of_mem _ (A.valid i)) (mem_image_of_mem _ (C.valid i)) hne hi
  rw [image_image] at hl hu
  refine ⟨hl,fun hj hc s hs ↦ ?_⟩
  have hd : uniqueAway z I j (A.state i) := by
    intro u h₁ v h₂ eu ne
    exact hu hc (mem_erase.mpr ⟨fun h ↦ ne (congrArg f h),mem_image_of_mem _ h₁⟩)
      (mem_erase.mpr ⟨fun h ↦ ne (eu.trans (congrArg f h)),mem_image_of_mem _ h₂⟩) eu
  let w (l : ℕ) (t : ℤ) := (m:ℤ)*t + (2*(a:ℤ)-m)*l
  have hw (l r : ℕ) (x y : ℤ) : w (l+r) (x+y) = w l x + w r y := by
    unfold w
    push_cast
    ring
  obtain ⟨U,hU,pu⟩ := A.extractLinear i (fun l t ↦ 0 < w l t)
    (fun l r x y h ↦ by rw [hw] at h; omega) hp
  obtain ⟨V,hV,pv⟩ := C.extractLinear i (fun l t ↦ w l t < 0)
    (fun l r x y h ↦ by rw [hw] at h; omega) hq
  rw [← hi] at hV
  exact floorSlopeExcursion (a := a) hm hj hs hd hU hV pu pv

theorem slopeGrowth (hm : 2 ≤ m) (e : A.state 0 = C.state 0)
    (hp : 0 < A.score a m) (hq : C.score a m < 0) :
    count z I j < count z I (j+1) ∧
      (0 < j → count z I (j+1) ≤ count z I j + 1 →
        ∀ s : ℕ, count z I j ≤ j+s → 4*(j+1+s) ≤ m*(s+1)^2) := by
  obtain ⟨hl,hu⟩ := floorSlopeGrowth hm e hp hq
  exact ⟨hl,fun hj hc s hs ↦ cornerCount_relax (hu hj hc s hs)⟩

end RokickiConstant.MarkedMoments.Lag.Words.Loops

#print axioms RokickiConstant.MarkedMoments.Lag.Words.Loops.slopeGrowth
