/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import Mathlib.Tactic.Ring
import research.PrimeWordLoopBinary
import research.PrimeWordSlopeWindow
import research.PrimeWordSlopeFloor

/-! # Linear observables of a binary walk and its first returns -/

open Finset
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Words.Loops

variable {z : ℕ → Fin 2} {I : Finset ℕ} {j : ℕ}

namespace Walk

/-- Twice the centered sum, computed from the original walk totals. -/
noncomputable def score (A : Walk z I j) (a m : ℕ) : ℤ :=
  m * A.total + (2*(a:ℤ)-m)*A.len

theorem scaledSlopeSum (a m n : ℕ) (z : ℕ → Fin 2) (f : ℕ → ℕ) :
    (m:ℤ) * (∑ i ∈ range n, weight z (f i)) + (2*(a:ℤ)-m)*n =
      2 * ∑ i ∈ range n, slopeWeight a m z (f i) := by
  have h (i : ℕ) : 2 * slopeWeight a m z i = (m:ℤ)*weight z i + (2*(a:ℤ)-m) := by
    unfold slopeWeight weight valDigit
    split
    · rename_i he; rw [he]; ring
    · rename_i he; rw [show (z i).val = 0 by omega]; ring
  rw [mul_sum _ _ (2:ℤ)]
  simp only [h,sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul]
  rw [mul_comm (n:ℤ)]

theorem score_eq (A : Walk z I j) (a m : ℕ) :
    A.score a m = 2 * ∑ i ∈ range A.len, slopeWeight a m z (A.atStep i) :=
  scaledSlopeSum a m A.len z A.atStep

/-- The cut argument applies to any predicate that depends only on length
and total, provided a favorable concatenation has a favorable part. -/
theorem extractLinear (A : Walk z I j) (start : ℕ) (good : ℕ → ℤ → Prop)
    (hadd : ∀ l r x y, good (l+r) (x+y) → good l x ∨ good r y)
    (h : good A.len A.total) :
    ∃ C : Walk z I j, C.firstReturn (A.state start) ∧ good C.len C.total := by
  let E (n : ℕ) := ∃ C : Walk z I j, C.len = n ∧ C.state 0 = A.state start ∧ good C.len C.total
  have hx : ∃ n, E n := by
    obtain ⟨C,e,h₀,ht⟩ := A.cut start A.len A.pos (congrArg (word z j) (A.cycle start))
    rw [sum_shift A.value_cycle] at ht
    exact ⟨A.len,C,e,h₀,by rwa [e,ht]⟩
  obtain ⟨C,e,h₀,ht⟩ := Nat.find_spec hx
  refine ⟨C,⟨h₀,?_⟩,ht⟩
  intro i hi hi' he
  obtain ⟨D,d₁,d₂,d₃⟩ := C.cut 0 i hi (by rw [zero_add,he,h₀])
  obtain ⟨E',e₁,e₂,e₃⟩ := C.cut i (C.len-i) (by omega)
    (by rw [Nat.add_sub_of_le hi'.le,C.end_state,he,h₀])
  have hu : C.total = D.total + E'.total := by
    rw [d₃,e₃]
    simp only [zero_add]
    exact (show C.total = ∑ r ∈ range (i+(C.len-i)), C.value r by
      rw [Nat.add_sub_of_le hi'.le];rfl).trans (sum_range_add _ _ _)
  rcases hadd D.len E'.len D.total E'.total (by rwa [← hu,d₁,e₁,Nat.add_sub_of_le hi'.le])
      with hd | he'
  · exact Nat.find_min hx (show i < Nat.find hx by omega) ⟨D,d₁,d₂.trans h₀,hd⟩
  · exact Nat.find_min hx (show C.len-i < Nat.find hx by omega)
      ⟨E',e₁,e₂.trans he,he'⟩

variable {A C : Walk z I j} {a m : ℕ}

theorem floorSlopeCompare (hp : 0 < A.score a m) (hq : C.score a m < 0)
    {x y s : ℕ} (he : ∀ r, r+s+1 < A.len+C.len → A.value (x+r) = C.value (y+r)) :
    A.len+C.len ≤ m*cornerCount s := by
  have hw := periodDeterminantLaw_proof (fun i ↦ A.value (x+i)) (fun i ↦ C.value (y+i))
    _ _ s 2 A.pos C.pos
    (fun n ↦ by simpa only [Nat.add_assoc] using A.value_cycle (x+n))
    (fun n ↦ by simpa only [Nat.add_assoc] using C.value_cycle (y+n))
    (by intro i; unfold value weight; split <;> split <;> decide) he
  rw [sum_shift A.value_cycle x,sum_shift C.value_cycle y] at hw
  let D := (C.len:ℤ)*A.total - (A.len:ℤ)*C.total
  have hlo : 2*((A.len:ℤ)+C.len) ≤ (m:ℤ)*D := by
    have h₁ : 2 ≤ A.score a m := by rw [score_eq] at hp ⊢; omega
    have h₂ : C.score a m ≤ -2 := by rw [score_eq] at hq ⊢; omega
    have e : (m:ℤ)*D = C.len*A.score a m - A.len*C.score a m := by
      unfold D score; ring
    rw [e]
    nlinarith only [mul_le_mul_of_nonneg_left h₁ (Int.natCast_nonneg C.len),
      mul_le_mul_of_nonneg_left h₂ (Int.natCast_nonneg A.len)]
  let u := s/2
  let v := s-u
  have hu : D ≤ (u:ℤ)*(u+1)+(v:ℤ)*(v+1) := by
    change 2*D ≤ ((2:ℕ):ℤ)*((u:ℤ)*(u+1)+(v:ℤ)*(v+1)) at hw
    omega
  have harea : (u:ℤ)*(u+1)+(v:ℤ)*(v+1) = 2*(cornerCount s:ℤ) := by
    exact_mod_cast cornerCount_area s
  rw [harea] at hu
  exact_mod_cast (show (A.len:ℤ)+C.len ≤ (m:ℤ)*cornerCount s by
    nlinarith only [hlo,mul_le_mul_of_nonneg_left hu (Int.natCast_nonneg m)])

theorem slopeCompare (hp : 0 < A.score a m) (hq : C.score a m < 0)
    {x y s : ℕ} (he : ∀ r, r+s+1 < A.len+C.len → A.value (x+r) = C.value (y+r)) :
    0 < s ∧ 4*(A.len+C.len) ≤ m*(s+1)^2 := by
  have h := floorSlopeCompare hp hq he
  refine ⟨?_,cornerCount_relax h⟩
  by_contra! hs
  have := A.pos
  rw [show s = 0 by omega,show cornerCount 0 = 0 by decide,mul_zero] at h
  omega

end Walk

end RokickiConstant.MarkedMoments.Lag.Words.Loops

#print axioms RokickiConstant.MarkedMoments.Lag.Words.Loops.Walk.extractLinear
#print axioms RokickiConstant.MarkedMoments.Lag.Words.Loops.Walk.slopeCompare
