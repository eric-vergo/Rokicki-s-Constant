/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagPackCore

/-! # Packing disjoint neighborhoods along a shortest odd walk -/

open Finset Filter Real
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Packing

variable {S : Finset ℕ} {D g k : ℕ}

theorem leastOdd.separated (hg : leastOdd S g) {x y : ℤ} {i j : ℕ}
    (hx : Walk S (2*i+1) x) (hy : Walk S (2*j+1) y) (h : x < y) :
    x + (max 1 g : ℕ) ≤ y := by
  obtain ⟨a,ha,hm⟩ := hg
  by_contra! ht
  have := hm ((g+x-y:ℤ).toNat) (a+i+j+1) (((ha.plus hx).diff hy).at (by omega) (by omega))
  omega

private theorem packed (hd : 1 ≤ D) (hs : S ⊆ Icc 1 D) (hg : leastOdd S g) (hb : g ≤ D)
    (hw : Walk S (2*k+1) g) (hm : ∀ i, Walk S (2*i+1) g → k ≤ i) :
    (k/2+1)*S.card*max 1 g ≤ 4*D := by
  have hp : ∀ j : ℕ, ∃ z : ℤ, j ≤ k/2 →
      z.natAbs ≤ D ∧ Walk S (4*j) z ∧ Walk S (2*k+1-4*j) (g-z) := by
    intro j
    by_cases h : j ≤ k/2
    · obtain ⟨z,hz⟩ := hw.split (by simpa using hb) hs (by omega : 4*j ≤ 2*k+1)
      exact ⟨z,fun _ ↦ hz⟩
    exact ⟨0,fun ht ↦ (h ht).elim⟩
  choose p hp using hp
  have hshort {i j d e : ℕ} (hi : i ≤ k/2) (hj : j ≤ k/2)
      (hd : d ∈ S) (he : e ∈ S) (heq : p i+d = p j+e) : j ≤ i := by
    have h := ((((hp i hi).2.1.add hd).sub he).plus (hp j hj).2.2)
    have := hm (k-2*j+2*i+1) (h.at (by omega) (by omega))
    omega
  let X := range (k/2+1) ×ˢ S ×ˢ range (max 1 g)
  let f (t : ℕ × ℕ × ℕ) := (p t.1 + t.2.1 + t.2.2 + (D:ℤ)).toNat
  have he : ∀ t ∈ X, ((f t : ℕ) : ℤ) = p t.1 + t.2.1 + t.2.2 + (D:ℤ) ∧ f t < 4*D := by
    rintro ⟨i,d,a⟩ ht
    simp only [X,mem_product,mem_range] at ht
    have h₁ := (hp i (by omega)).1
    have h₂ := mem_Icc.mp (hs ht.2.1)
    dsimp only [f]
    constructor <;> omega
  have hcard : X.card ≤ (range (4*D)).card := by
    refine card_le_card_of_injOn f (fun u hu ↦ mem_range.mpr (he u hu).2) ?_
    rintro ⟨i,d,a⟩ hi ⟨j,e,b⟩ hj hij
    have h := (he _ hi).1.symm.trans ((congrArg Nat.cast hij).trans (he _ hj).1)
    change (i,d,a) ∈ X at hi
    change (j,e,b) ∈ X at hj
    simp only [X,mem_product,mem_range] at hi hj
    dsimp only at h
    have ha := (hp i (by omega)).2.1.add hi.2.1
    have hb := (hp j (by omega)).2.1.add hj.2.1
    have ha' := ha.at (show 4*i+1 = 2*(2*i)+1 by omega) rfl
    have hb' := hb.at (show 4*j+1 = 2*(2*j)+1 by omega) rfl
    have h₁ : p i + d = p j + e := by
      rcases lt_trichotomy (p i+d) (p j+e) with h₁|h₁|h₁
      · have := hg.separated ha' hb' h₁
        omega
      · exact h₁
      have := hg.separated hb' ha' h₁
      omega
    have h₂ := hshort (by omega) (by omega) hi.2.1 hj.2.1 h₁
    have h₃ := hshort (by omega) (by omega) hj.2.1 hi.2.1 h₁.symm
    obtain rfl : i = j := by omega
    congr 1
    exact Prod.ext (by dsimp; omega) (by dsimp; omega)
  simpa only [X,card_product,card_range,mul_assoc] using hcard

theorem oddWalkLaw_proof : oddWalkLaw := by
  intro D S hn hs
  obtain ⟨g,hg⟩ := leastOdd.exists_of_nonempty hn
  have hw : ∃ k : ℕ, Walk S (2*k+1) g := by
    obtain ⟨i,hi,_⟩ := hg
    exact ⟨i,hi⟩
  classical
  let k := Nat.find hw
  have hk : Walk S (2*k+1) g := Nat.find_spec hw
  have hm (i : ℕ) (hi : Walk S (2*i+1) g) : k ≤ i := Nat.find_min' hw hi
  obtain ⟨a,ha⟩ := hn
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp (hs ha)
  have hb : g ≤ D := by
    obtain ⟨_,_,hl⟩ := hg
    exact (hl a 0 ((Walk.zero.add ha).at rfl (by omega))).trans h₂
  refine ⟨g,k,hg.core,hb,hk,?_⟩
  have h := packed (h₁.trans h₂) hs hg hb hk hm
  refine le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (by omega : 2*k+1 ≤ 4*(k/2+1)))) ?_
  linarith only [h]

end RokickiConstant.MarkedMoments.Lag.Packing
#print axioms RokickiConstant.MarkedMoments.Lag.Packing.oddWalkLaw_proof
