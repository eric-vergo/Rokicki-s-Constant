/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeWordLoopWalk

/-! # Matching long suffixes of first returns to a branch -/

open Finset
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Words.Loops

variable {z : ℕ → Fin 2} {I : Finset ℕ} {j : ℕ} {B : Block j} {A C : Walk z I j}

theorem stay (d : uniqueAway z I j B) (ha : A.firstReturn B)
    {a b : ℕ} (ea : 0 < a) (e : A.state a = C.state b) (n : ℕ) (hn : a+n ≤ A.len) :
    A.state (a+n) = C.state (b+n) := by
  induction n with
  | zero => exact e
  | succ n ih =>
    exact Walk.next (d _ (A.valid _) _ (C.valid _) (ih (by omega))
      (ha.2 (a+n) (by omega) (by omega)))

private theorem no_repeat (d : uniqueAway z I j B) (ha : A.firstReturn B)
    {a b : ℕ} (ea : 0 < a) (eab : a < b) (eb : b ≤ A.len) (e : A.state a = A.state b) :
    False := by
  have h := stay d ha (ea.trans eab) e.symm (A.len-b) (by omega)
  rw [Nat.add_sub_of_le eb,A.end_state,ha.1] at h
  exact ha.2 _ (by omega) (by omega) h.symm

private theorem card_path (d : uniqueAway z I j B) (ha : A.firstReturn B)
    {n : ℕ} (hn : n ≤ A.len) :
    ((Icc 1 n).image A.state).card = n := by
  rw [card_image_iff.mpr, Nat.card_Icc]
  · omega
  intro a h₁ b h₂ e
  rw [mem_coe,mem_Icc] at h₁ h₂
  rcases lt_trichotomy a b with h|h|h
  · exact (no_repeat d ha (by omega) h (by omega) e).elim
  · exact h
  · exact (no_repeat d ha (by omega) h (by omega) e.symm).elim

/-- A collision early enough on the first cycle gives the required
overlap. The second cycle need not be aligned in advance. -/
private theorem meet {s : ℕ} (h : (I.image (word z j)).card ≤ j+s)
    (d : uniqueAway z I j B) (ha : A.firstReturn B) (hc : C.firstReturn B) :
    ∃ a b : ℕ, 0 < a ∧ a ≤ A.len ∧ a+C.len ≤ j+s+1 ∧ A.state a = C.state b := by
  by_cases h₀ : A.len+C.len ≤ j+s+1
  · exact ⟨A.len,C.len,A.pos,le_rfl,h₀,by rw [A.end_state,C.end_state,ha.1,hc.1]⟩
  let n := j+s+1-C.len
  let X := (Icc 1 n).image A.state
  let Y := (Icc 1 C.len).image C.state
  have hu : X ∪ Y ⊆ I.image (word z j) := by
    intro w hw
    rcases mem_union.mp hw with hw|hw
    · obtain ⟨i,_,rfl⟩ := mem_image.mp hw
      exact mem_image_of_mem _ (A.valid i)
    · obtain ⟨i,_,rfl⟩ := mem_image.mp hw
      exact mem_image_of_mem _ (C.valid i)
  have hd : ¬Disjoint X Y := by
    intro hh
    have hf := (card_le_card hu).trans h
    rw [card_union_of_disjoint hh,show X.card = n from card_path d ha (by unfold n;omega),
      show Y.card = C.len from card_path d hc le_rfl] at hf
    unfold n at hf
    omega
  obtain ⟨w,hx,hy⟩ := not_disjoint_iff.mp hd
  obtain ⟨a,ha',rfl⟩ := mem_image.mp hx
  obtain ⟨b,_,he⟩ := mem_image.mp hy
  rw [mem_Icc] at ha'
  unfold n at ha'
  exact ⟨a,b,by omega,by omega,by omega,he.symm⟩

theorem sharpExcursionLaw_proof : sharpExcursionLaw := by
  intro z I j s hj h B d A C ha hc hp hq
  obtain ⟨a,b,ea,ua,eb,e⟩ := meet h d ha hc
  have hl : j < A.len+C.len := by
    by_contra! hn
    have h₀ := Walk.sharp_compare hp hq (a := 0) (b := 0) (s := 0)
      (fun r hr ↦ Walk.value_eq (ha.1.trans hc.1.symm) (by omega))
    have := A.pos
    norm_num at h₀
    omega
  let r := min s (A.len+C.len-j-1)
  have hb : 2*(A.len+C.len) ≤ (r+1)^2 := by
    refine Walk.sharp_compare hp hq (a := a) (b := b) ?_
    intro i hi
    let m := min i (A.len-a)
    have em : m ≤ i := min_le_left _ _
    have h₁ := stay d ha ea e m (by unfold m; omega)
    have h₂ := Walk.value_eq h₁ (show i-m < j by unfold m r at *; omega)
    simpa only [Nat.add_assoc,Nat.add_sub_of_le em] using h₂
  have he : j+r+1 ≤ A.len+C.len := by unfold r;omega
  have hr : r ≤ s := min_le_left _ _
  exact lt_of_lt_of_le (by nlinarith only [he,hb] : 2*j < r^2) (Nat.pow_le_pow_left hr _)

theorem excursionLaw_proof : excursionLaw := by
  intro z I j s hj h B d A C ha hc hp hq
  have := sharpExcursionLaw_proof z I j s hj h B d A C ha hc hp hq
  omega

end RokickiConstant.MarkedMoments.Lag.Words.Loops

#print axioms RokickiConstant.MarkedMoments.Lag.Words.Loops.excursionLaw_proof
#print axioms RokickiConstant.MarkedMoments.Lag.Words.Loops.sharpExcursionLaw_proof
