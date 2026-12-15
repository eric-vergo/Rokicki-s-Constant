/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeWordSlopeWalk

/-! # Shared suffixes of the two first excursions -/

open Finset
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Words.Loops

variable {z : ℕ → Fin 2} {I : Finset ℕ} {j : ℕ} {B : Block j} {A C : Walk z I j}

/-- Until the first return to the branch, a state determines its distance
to the branch. This also counts the final state at distance zero. -/
theorem firstPathCard (d : uniqueAway z I j B) (ha : A.firstReturn B)
    {n : ℕ} (hn : n ≤ A.len) :
    ((Icc 1 n).image A.state).card = n := by
  have h {i l : ℕ} (hi : 0 < i) (hl : l ≤ A.len)
      (e : A.state i = A.state l) : l ≤ i := by
    by_contra! hh
    have he := stay d ha (hi.trans hh) e.symm (A.len-l) (by omega)
    rw [Nat.add_sub_of_le hl,A.end_state,ha.1] at he
    exact ha.2 _ (by omega) (by omega) he.symm
  rw [card_image_iff.mpr, Nat.card_Icc]
  · omega
  intro i hi l hl e
  rw [mem_coe,mem_Icc] at hi hl
  exact le_antisymm (h hl.1 (hi.2.trans hn) e.symm) (h hi.1 (hl.2.trans hn) e)

/-- Stop the first path when it first meets the second path. All preceding
states and the entire second path count separately. -/
theorem firstIntersection (d : uniqueAway z I j B)
    (ha : A.firstReturn B) (hc : C.firstReturn B) :
    ∃ x y : ℕ, 0 < x ∧ x ≤ A.len ∧ x+C.len ≤ count z I j+1 ∧ A.state x = C.state y := by
  let Y := (Icc 1 C.len).image C.state
  have h : ∃ n : ℕ, A.state (n+1) ∈ Y := by
    refine ⟨A.len-1,mem_image.mpr ⟨C.len,mem_Icc.mpr ⟨C.pos,le_rfl⟩,?_⟩⟩
    rw [Nat.sub_add_cancel A.pos,A.end_state,C.end_state,ha.1,hc.1]
  let n := Nat.find h
  have hn : n < A.len := by
    by_contra! hle
    apply Nat.find_min h (show A.len-1 < Nat.find h by have := A.pos; unfold n at hle; omega)
    refine mem_image.mpr ⟨C.len,mem_Icc.mpr ⟨C.pos,le_rfl⟩,?_⟩
    rw [Nat.sub_add_cancel A.pos,A.end_state,C.end_state,ha.1,hc.1]
  let X := (Icc 1 n).image A.state
  have hd : Disjoint X Y := by
    rw [disjoint_left]
    intro w hw hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
    rw [mem_Icc] at hi
    apply Nat.find_min h (show i-1 < Nat.find h by unfold n at hi; omega)
    rwa [Nat.sub_add_cancel hi.1]
  have hu : X ∪ Y ⊆ I.image (word z j) := by
    intro w hw
    rcases mem_union.mp hw with hw|hw
    · obtain ⟨i,_,rfl⟩ := mem_image.mp hw
      exact mem_image_of_mem _ (A.valid i)
    · obtain ⟨i,_,rfl⟩ := mem_image.mp hw
      exact mem_image_of_mem _ (C.valid i)
  have hsize := card_le_card hu
  rw [card_union_of_disjoint hd,show X.card = n from firstPathCard d ha hn.le,
    show Y.card = C.len from firstPathCard d hc le_rfl] at hsize
  obtain ⟨y,_,hy⟩ := mem_image.mp (Nat.find_spec h)
  exact ⟨n+1,y,Nat.succ_pos _,hn,by unfold count; omega,hy.symm⟩

/-- Increasing the allowed excess by one pays for two more vertices
when the excess is positive and the denominator is at least two. -/
theorem slopeStep {m n s : ℕ} (hm : 2 ≤ m) (hs : 0 < s)
    (h : 4*n ≤ m*(s+1)^2) : 4*(n+2) ≤ m*(s+1+1)^2 := by
  have hu := Nat.mul_le_mul_left m (show 4 ≤ 2*s+3 by omega)
  nlinarith only [hu,h,hm]

theorem slopeExtend {m n s t : ℕ} (hm : 2 ≤ m) (hs : 0 < s)
    (h : 4*(n+s) ≤ m*(s+1)^2) (ht : s ≤ t) : 4*(n+t) ≤ m*(t+1)^2 := by
  induction t, ht using Nat.le_induction with
  | base => exact h
  | succ t ht ih =>
    have := slopeStep hm (hs.trans_le ht) ih
    omega

theorem floorSlopeExcursion {a m s : ℕ} (hm : 2 ≤ m) (hj : 0 < j)
    (h : count z I j ≤ j+s) (d : uniqueAway z I j B)
    (ha : A.firstReturn B) (hc : C.firstReturn B)
    (hp : 0 < A.score a m) (hq : C.score a m < 0) :
    j+1+s ≤ m*cornerCount s := by
  obtain ⟨x,y,hx,ux,hy,e⟩ := firstIntersection d ha hc
  have hl : j < A.len+C.len := by
    by_contra! hn
    exact (Nat.lt_irrefl 0) (Walk.slopeCompare hp hq (x := 0) (y := 0) (s := 0)
      (fun r hr ↦ Walk.value_eq (ha.1.trans hc.1.symm) (by omega))).1
  let r := min s (A.len+C.len-j-1)
  have he (i : ℕ) (hi : i+r+1 < A.len+C.len) : A.value (x+i) = C.value (y+i) := by
    let l := min i (A.len-x)
    have h₁ := stay d ha hx e l (by unfold l; omega)
    have h₂ := Walk.value_eq h₁ (show i-l < j by unfold l r at *; omega)
    simpa only [Nat.add_assoc,Nat.add_sub_of_le (show l ≤ i from min_le_left _ _)] using h₂
  exact floorSlopeExtend hm (le_trans (show j+1+r ≤ A.len+C.len by unfold r; omega)
    (Walk.floorSlopeCompare hp hq he)) (min_le_left _ _)

theorem slopeExcursion {a m s : ℕ} (hm : 2 ≤ m) (hj : 0 < j)
    (h : count z I j ≤ j+s) (d : uniqueAway z I j B)
    (ha : A.firstReturn B) (hc : C.firstReturn B)
    (hp : 0 < A.score a m) (hq : C.score a m < 0) :
    4*(j+1+s) ≤ m*(s+1)^2 :=
  cornerCount_relax (floorSlopeExcursion hm hj h d ha hc hp hq)

end RokickiConstant.MarkedMoments.Lag.Words.Loops

#print axioms RokickiConstant.MarkedMoments.Lag.Words.Loops.slopeExcursion
