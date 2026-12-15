/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagPackWalk

/-! # The smallest nonnegative displacement of an odd walk -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Packing

variable {S : Finset ℕ} {g k n : ℕ} {x : ℤ}

def leastOdd (S : Finset ℕ) (g : ℕ) : Prop :=
  ∃ i : ℕ, Walk S (2*i+1) g ∧ ∀ y j : ℕ, Walk S (2*j+1) y → g ≤ y

private theorem Walk.divisible (h : Walk S k x) {a : ℕ} (ha : ∀ d ∈ S, a ∣ d) :
    (a:ℤ) ∣ x := by
  induction h with
  | zero => exact dvd_zero _
  | @add _ _ d _ hd ih => exact dvd_add ih (by exact_mod_cast ha d hd)
  | @sub _ _ d _ hd ih => exact dvd_sub ih (by exact_mod_cast ha d hd)

private theorem Walk.parity (h : Walk S k x) {q : ℕ}
    (hq : ∀ d ∈ S, ∃ j : ℕ, d = (2*j+1)*q) :
    ∃ z : ℤ, x = (2*z+k)*q := by
  induction h with
  | zero => exact ⟨0,by simp⟩
  | add _ hd ih =>
    obtain ⟨t,ht⟩ := hq _ hd
    obtain ⟨z,hz⟩ := ih
    refine ⟨z+t,?_⟩
    rw [hz,ht]
    push_cast
    ring
  | sub _ hd ih =>
    obtain ⟨t,ht⟩ := hq _ hd
    obtain ⟨z,hz⟩ := ih
    refine ⟨z-t-1,?_⟩
    rw [hz,ht]
    push_cast
    ring

private theorem odd_multiple (hg : 0 < g) (h : leastOdd S g)
    (w : Walk S (2*k+1) n) : ∃ j : ℕ, n = (2*j+1)*g := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    obtain ⟨i,hi,hm⟩ := h
    rcases (hm n k w).eq_or_lt with hn|hn
    · exact ⟨0,by simpa using hn.symm⟩
    have h₂ : 2*g ≤ n := by
      by_contra! ht
      have := hm (2*g-n) (2*i+k+1) (((hi.plus hi).diff w).at (by omega) (by omega))
      omega
    have hw : Walk S (2*(k+2*i+1)+1) ((n-2*g:ℕ):ℤ) :=
      (w.diff (hi.plus hi)).at (by omega) (by omega)
    obtain ⟨j,hj⟩ := ih (n-2*g) (by omega) hw
    refine ⟨j+1,?_⟩
    rw [show 2*(j+1)+1 = (2*j+1)+2 by omega,add_mul,← hj]
    omega

theorem leastOdd.core (h : leastOdd S g) : core S g := by
  obtain ⟨i,hi,hm⟩ := h
  refine ⟨fun a ha ↦ ?_,fun hg d hd ↦ ?_,?_⟩
  · exact_mod_cast hi.divisible ha
  · exact odd_multiple (k := 0) hg ⟨i,hi,hm⟩ ((Walk.zero.add hd).at rfl (by omega))
  rintro rfl ⟨q,hq,h⟩
  obtain ⟨z,hz⟩ := hi.parity h
  have ht : (q:ℤ) ≠ 0 := by omega
  exact (show (2*z+((2*i+1:ℕ):ℤ)) ≠ 0 by omega)
    ((mul_eq_zero.mp (by simpa using hz.symm : (2*z+((2*i+1:ℕ):ℤ)) * (q:ℤ) = 0)).resolve_right ht)

theorem leastOdd.exists_of_nonempty (hs : S.Nonempty) : ∃ g : ℕ, leastOdd S g := by
  classical
  have hw : ∃ n : ℕ, ∃ k : ℕ, Walk S (2*k+1) n := by
    obtain ⟨a,ha⟩ := hs
    exact ⟨a,0,(Walk.zero.add ha).at rfl (by omega)⟩
  obtain ⟨k,hk⟩ := Nat.find_spec hw
  exact ⟨Nat.find hw,k,hk,fun _ j hj ↦ Nat.find_min' hw ⟨j,hj⟩⟩

end RokickiConstant.MarkedMoments.Lag.Packing
#print axioms RokickiConstant.MarkedMoments.Lag.Packing.leastOdd.core
