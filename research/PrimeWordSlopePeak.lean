/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeWordSlope
import research.PrimeWordSlopeBlocks

/-! # Word counts and arbitrary truncations of the two-block construction -/

open Finset
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Words.Loops

variable {a m k t K x y u v : ℕ} {z : ℕ → Fin 2}

theorem slopeFeasible.bound (h : slopeFeasible a m k t)
    (ha : 0 < a) (ham : a < m) (hk : 0 < k) : k+t ≤ m*cornerCount t := by
  obtain ⟨z,x,y,u,v,⟨hx,hu,e,f,g,hp,hq⟩,hc⟩ := h
  exact floorSlopeLoopLaw_proof a m ha ham z k t hk
    ((Icc x y ∪ Icc u v).image (word z k)) hc x y u v hx hu e f g
    (fun _ hi ↦ mem_image_of_mem _ (mem_union_left _ hi))
    (fun _ hi ↦ mem_image_of_mem _ (mem_union_right _ hi)) hp hq

theorem slopeOpposite.shorten (h : slopeOpposite a m z K x y u v) (hk : k ≤ K) :
    slopeOpposite a m z k x y u v := by
  have pr {r s : ℕ} (e : word z K r = word z K s) :
      word z k r = word z k s := funext fun i ↦ congrFun e (i.castLE hk)
  obtain ⟨hx,hu,e,f,g,hp,hq⟩ := h
  exact ⟨hx,hu,pr e,pr f,pr g,hp,hq⟩

theorem slopeOpposite.grow (h : slopeOpposite a m z k x y u v) (hm : 2 ≤ m) :
    visits z k x y u v < visits z (k+1) x y u v := by
  let I := Icc x y ∪ Icc u v
  obtain ⟨hx,hu,e,f,g,hp,hq⟩ := h
  obtain ⟨A,ea,ta⟩ := slopeInterval (I := I) a m hx e subset_union_left
  obtain ⟨C,ec,tc⟩ := slopeInterval (I := I) a m hu g subset_union_right
  exact (floorSlopeGrowth (a := a) (A := A) (C := C) hm (by rw [ea,ec,f])
    (by rw [ta]; omega) (by rw [tc]; omega)).1

theorem slopeOpposite.truncate (h : slopeOpposite a m z K x y u v)
    (hm : 2 ≤ m) (hk : k ≤ K) : visits z k x y u v + K ≤ visits z K x y u v + k := by
  induction K, hk using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    have hj := h.shorten (Nat.le_succ j)
    have := ih hj
    have := hj.grow hm
    omega

open Slope

theorem slopePeakLaw_proof : slopePeakLaw := by
  intro a m b r P n ha ham hb hr hP hmul hn Q v t
  let l := a*r-1
  have hl : l+1 = a*r := Nat.sub_add_cancel (Nat.mul_pos ha hr)
  let K := l*P+(P-b)+1
  have e : P+Q = m*b*r := by
    change P+(l*P+r) = _
    rw [← hmul]
    nlinarith only [congrArg (· * P) hl]
  have hK : K+t = P+Q := by
    change l*P+(P-b)+1+(b+r-1) = P+(l*P+r)
    omega
  have hQ : 0 < Q := by unfold Q; omega
  have h₁ := run_period P b
  have h₂ := second_period P b l r
  have h₃ := run_total hP hmul
  have h₄ := second_total hP hmul hl
  let z := splice P Q n (run P b) (second P b l r)
  obtain ⟨hpos,hneg⟩ := splice_totals h₁ h₃ h₄ n
  obtain ⟨ex,ey,hc⟩ := splice_words (k := K) (hb.trans_le hP) hQ h₁ h₂
    (fun i hi ↦ agree P b l r i (by unfold K at hi; omega)) n
  change visits z K 0 Q Q v ≤ P+Q at hc
  have h : slopeOpposite a m z K 0 Q Q v := by
    refine ⟨hQ,by unfold v; omega,ex,ex,ey,?_,?_⟩
    · simp only [Nat.sub_zero,zero_add]
      exact lt_of_lt_of_eq (by decide : (0:ℤ) < 1) hpos.symm
    · exact lt_of_eq_of_lt hneg (by omega)
  refine ⟨z,hpos,hneg,fun k _ hk ↦ ?_⟩
  have hle : k ≤ K := by omega
  exact ⟨h.shorten hle,by have := h.truncate (by omega) hle; omega⟩

end RokickiConstant.MarkedMoments.Lag.Words.Loops

#print axioms RokickiConstant.MarkedMoments.Lag.Words.Loops.slopeOpposite.truncate
#print axioms RokickiConstant.MarkedMoments.Lag.Words.Loops.slopePeakLaw_proof
