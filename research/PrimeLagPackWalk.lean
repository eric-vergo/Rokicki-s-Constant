/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagPackTargets

/-! # Concatenating signed steps and retaining bounded partial sums -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Packing

variable {S : Finset ℕ} {k l i B : ℕ} {x y : ℤ}

theorem Walk.plus (h : Walk S k x) (g : Walk S l y) : Walk S (k+l) (x+y) := by
  induction g with
  | zero => simpa using h
  | add _ ha ih => rw [← add_assoc,← add_assoc]; exact ih.add ha
  | sub _ ha ih => rw [← add_assoc,← add_sub_assoc]; exact ih.sub ha

theorem Walk.neg (h : Walk S k x) : Walk S k (-x) := by
  induction h with
  | zero => simpa using (Walk.zero (S := S))
  | @add _ z a _ ha ih =>
    rw [show -(z + (a:ℤ)) = -z-a by omega]
    exact ih.sub ha
  | @sub _ z a _ ha ih =>
    rw [show -(z - (a:ℤ)) = -z+a by omega]
    exact ih.add ha

theorem Walk.diff (h : Walk S k x) (g : Walk S l y) : Walk S (k+l) (x-y) := by
  rw [sub_eq_add_neg]
  exact h.plus g.neg

theorem Walk.at (h : Walk S k x) (hl : k = l) (hy : x = y) : Walk S l y :=
  hl ▸ hy ▸ h

private theorem take_pos (h : Walk S k x) (hx : 0 < x) :
    ∃ a ∈ S, Walk S (k-1) (x-a) := by
  induction h with
  | zero => omega
  | add h ha _ => exact ⟨_,ha,by simpa using h⟩
  | @sub k z b h hb ih =>
    obtain ⟨a,ha,hu⟩ := ih (by omega)
    have hk : 0 < k := by
      by_contra! hn
      obtain rfl : k = 0 := by omega
      cases h
      omega
    exact ⟨a,ha,(hu.sub hb).at (by omega) (by omega)⟩

private theorem take_step (h : Walk S (k+1) x) (hx : x.natAbs ≤ B)
    (hs : S ⊆ Icc 1 B) :
    ∃ y : ℤ, y.natAbs ≤ B ∧ Walk S k y ∧ Walk S 1 (x-y) := by
  rcases lt_trichotomy x 0 with hn|hn|hn
  · obtain ⟨a,ha,ht⟩ := take_pos h.neg (by omega)
    have := mem_Icc.mp (hs ha)
    exact ⟨x+a,by omega,ht.neg.at (by omega) (by omega),
      (Walk.zero.sub ha).at rfl (by omega)⟩
  · cases h with
    | add h ha =>
      have := mem_Icc.mp (hs ha)
      exact ⟨_,by omega,h,(Walk.zero.add ha).at rfl (by omega)⟩
    | sub h ha =>
      have := mem_Icc.mp (hs ha)
      exact ⟨_,by omega,h,(Walk.zero.sub ha).at rfl (by omega)⟩
  obtain ⟨a,ha,ht⟩ := take_pos h hn
  have := mem_Icc.mp (hs ha)
  exact ⟨x-a,by omega,ht,(Walk.zero.add ha).at rfl (by omega)⟩

theorem Walk.split (h : Walk S k x) (hx : x.natAbs ≤ B) (hs : S ⊆ Icc 1 B)
    (hi : i ≤ k) : ∃ y : ℤ, y.natAbs ≤ B ∧ Walk S i y ∧ Walk S (k-i) (x-y) := by
  induction k generalizing x with
  | zero =>
    obtain rfl : i = 0 := by omega
    exact ⟨x,hx,h,Walk.zero.at (by omega) (by omega)⟩
  | succ k ih =>
    rcases hi.eq_or_lt with hi|hi
    · subst i
      exact ⟨x,hx,h,Walk.zero.at (by omega) (by omega)⟩
    obtain ⟨z,hz,h₁,h₂⟩ := take_step h hx hs
    obtain ⟨y,hy,ha,hb⟩ := ih h₁ hz (by omega)
    exact ⟨y,hy,ha,(hb.plus h₂).at (by omega) (by omega)⟩

end RokickiConstant.MarkedMoments.Lag.Packing
#print axioms RokickiConstant.MarkedMoments.Lag.Packing.Walk.split
