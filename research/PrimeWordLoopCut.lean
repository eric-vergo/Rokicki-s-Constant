/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeWordLoopWalk

/-! # Closing a segment and extracting signed first returns -/

open Finset
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Words.Loops

variable {I : Finset ℕ} {j : ℕ}

/-- Repeat a finite closed sequence of overlapping words. -/
theorem close (f : ℕ → ℕ) (L : ℕ) (hL : 0 < L) (hf : ∀ i < L, f i ∈ I)
    (hl : ∀ i < L, primeBlock j (f i + 1) = primeBlock j (f (i+1)))
    (he : primeBlock j (f L) = primeBlock j (f 0)) :
    ∃ A : Walk I j, A.len = L ∧ A.state 0 = primeBlock j (f 0) ∧
      A.total = ∑ i ∈ range L, weight (f i) := by
  let g := fun i : ℕ ↦ f (i%L)
  have hc : Function.Periodic g L := by
    intro i
    simp only [g,Nat.add_mod_right]
  have hs (i : ℕ) : primeBlock j (g i+1) = primeBlock j (g (i+1)) := by
    have hm := Nat.mod_lt i hL
    unfold g
    rw [hl _ hm, ← Nat.mod_add_mod i L 1]
    rcases (Nat.succ_le_of_lt hm).eq_or_lt with h|h
    · rw [show i%L+1 = L from h,Nat.mod_self]
      exact he
    · rw [Nat.mod_eq_of_lt h]
  refine ⟨⟨g,L,hL,hc,fun i ↦ hf _ (Nat.mod_lt i hL),hs⟩,rfl,?_,?_⟩
  · simp [Walk.state,g]
  · apply sum_congr rfl
    intro i hi
    change weight (f (i%L)) = _
    rw [Nat.mod_eq_of_lt (mem_range.mp hi)]

namespace Walk

theorem cut (A : Walk I j) (a L : ℕ) (hL : 0 < L) (h : A.state (a+L) = A.state a) :
    ∃ C : Walk I j, C.len = L ∧ C.state 0 = A.state a ∧
      C.total = ∑ i ∈ range L, A.value (a+i) :=
  close (fun i ↦ A.atStep (a+i)) L hL (fun _ _ ↦ A.valid _) (fun _ _ ↦ A.link _) h

/-- Choose a shortest return with the prescribed strict sign.
An intermediate return splits it into two shorter closed walks. -/
theorem extract (A : Walk I j) (a : ℕ) (m : ℤ) (h : 0 < m*A.total) :
    ∃ C : Walk I j, C.firstReturn (A.state a) ∧ 0 < m*C.total := by
  let good (n : ℕ) := ∃ C : Walk I j, C.len = n ∧ C.state 0 = A.state a ∧ 0 < m*C.total
  have hx : ∃ n, good n := by
    obtain ⟨C,e,h₀,ht⟩ := A.cut a A.len A.pos (congrArg (primeBlock j) (A.cycle a))
    rw [sum_shift A.value_cycle] at ht
    exact ⟨A.len,C,e,h₀,by rwa [ht]⟩
  obtain ⟨C,e,h₀,ht⟩ := Nat.find_spec hx
  refine ⟨C,⟨h₀,?_⟩,ht⟩
  intro i hi hi' he
  obtain ⟨D,d₁,d₂,d₃⟩ := C.cut 0 i hi (by rw [zero_add,he,h₀])
  obtain ⟨E,e₁,e₂,e₃⟩ := C.cut i (C.len-i) (by omega)
    (by rw [Nat.add_sub_of_le hi'.le,C.end_state,he,h₀])
  have hu : C.total = D.total + E.total := by
    rw [d₃,e₃]
    simp only [zero_add]
    exact (show C.total = ∑ r ∈ range (i+(C.len-i)), C.value r by
      rw [Nat.add_sub_of_le hi'.le];rfl).trans (sum_range_add _ _ _)
  rw [hu,mul_add] at ht
  rcases lt_or_ge 0 (m*D.total) with hp|hp
  · exact Nat.find_min hx (show i < Nat.find hx by omega) ⟨D,d₁,d₂.trans h₀,hp⟩
  · exact Nat.find_min hx (show C.len-i < Nat.find hx by omega)
      ⟨E,e₁,e₂.trans he,by omega⟩

end Walk

end RokickiConstant.MarkedMoments.Lag.Words.Loops

#print axioms RokickiConstant.MarkedMoments.Lag.Words.Loops.Walk.extract
