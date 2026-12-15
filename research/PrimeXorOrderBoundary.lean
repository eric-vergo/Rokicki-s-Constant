/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeXorOrderBridgeTargets

/-! # Every even mask is a lag-one difference of two translates -/

open Finset
open scoped symmDiff
namespace RokickiConstant.PrimeXor
open DampedRace

private theorem boundary_range (a : ℕ) :
    range a ∆ shift (range a) 1 = ({a} : Finset ℕ) ∆ {0} := by
  ext i
  cases i with
  | zero => cases a <;> simp [mem_symmDiff,DampedRace.shift]
  | succ i =>
    have h : i+1 ∈ shift (range a) 1 ↔ i < a := by
      simp [DampedRace.shift, Nat.add_comm 1]
    rw [mem_symmDiff,mem_symmDiff,h]
    simp only [mem_singleton,mem_range]
    omega

private theorem boundary_aux (I : Finset ℕ) :
    ∃ J : Finset ℕ, J ∆ shift J 1 = if Even I.card then I else I ∆ {0} := by
  induction I using Finset.induction_on with
  | empty => exact ⟨∅,by simp [DampedRace.shift]⟩
  | @insert a I ha ih =>
    obtain ⟨J,hj⟩ := ih
    refine ⟨J ∆ range a,?_⟩
    have hd : shift (J ∆ range a) 1 = shift J 1 ∆ shift (range a) 1 :=
      image_symmDiff _ _ (add_right_injective _)
    have hi : I ∆ {a} = insert a I := by
      rw [symmDiff_eq_union (disjoint_singleton_right.mpr ha),union_singleton]
    rw [hd,symmDiff_symmDiff_symmDiff_comm,hj,boundary_range,card_insert_of_notMem ha]
    simp only [Nat.even_add_one]
    by_cases he : Even I.card
    · rw [ite_eq_left he,ite_eq_right (not_not.mpr he),← symmDiff_assoc,hi]
    · rw [ite_eq_right he,ite_eq_left he,symmDiff_symmDiff_symmDiff_comm,hi]
      simp

theorem even_boundary {I : Finset ℕ} (hi : I.Nonempty) (he : Even I.card) :
    ∃ J : Finset ℕ, J.Nonempty ∧ J ∆ shift J 1 = I := by
  obtain ⟨J,hj⟩ := boundary_aux I
  rw [ite_eq_left he] at hj
  refine ⟨J,nonempty_iff_ne_empty.mpr ?_,hj⟩
  rintro rfl
  exact hi.ne_empty (hj.symm.trans (by simp [DampedRace.shift]))

end RokickiConstant.PrimeXor

#print axioms RokickiConstant.PrimeXor.even_boundary
