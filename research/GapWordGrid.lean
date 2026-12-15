/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapWordSpreadTargets
import research.GapRankCode
import research.GapCoverPacking
import Mathlib.Combinatorics.Pigeonhole

/-! # Separated returns and packet residues -/

open Finset
namespace RokickiConstant.GapCarry

def separatedReturns (H d h q : ℕ) : Finset (Finset (Fin H)) :=
  (powersetCard q univ).filter fun J ↦
    ∀ j ∈ J, ∀ k ∈ J, j.val % (d*h+1) = k.val % (d*h+1)

theorem word_returns {I : Finset ℕ} {i H d h q : ℕ}
    (hm : (d*h+1)*q ≤ (I ∩ Ioc i (i+H)).card) :
    ∃ J ∈ separatedReturns H d h q, ∀ j ∈ J, i+(j.val+1) ∈ I := by
  obtain ⟨A,ha,hb⟩ := many_returns hm
  obtain ⟨r,_,hr⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (s := A) (t := range (d*h+1)) (f := fun j ↦ j.val % (d*h+1)) (n := q)
    (fun _ _ ↦ mem_range.mpr (Nat.mod_lt _ (by omega))) (by simp)
    (by rw [card_range,(mem_powersetCard.mp ha).2])
  obtain ⟨J,hj,hc⟩ := exists_subset_card_eq hr
  exact ⟨J,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hc⟩,
    fun _ hx _ hy ↦ (mem_filter.mp (hj hx)).2.trans (mem_filter.mp (hj hy)).2.symm⟩,
    fun _ hx ↦ hb _ (mem_filter.mp (hj hx)).1⟩

def returnIndex {H : ℕ} (d h : ℕ) (p : Fin H × Fin (h+1)) : Fin (H+d*h) :=
  ⟨p.1.val+d*p.2.val, Nat.add_lt_add_of_lt_of_le p.1.isLt (Nat.mul_le_mul_left d
    (Nat.le_of_lt_succ p.2.isLt))⟩

theorem return_card {H d h q : ℕ} (hd : 0 < d) {J : Finset (Fin H)}
    (hj : J ∈ separatedReturns H d h q) :
    ((J ×ˢ univ).image (returnIndex d h)).card = q*(h+1) := by
  obtain ⟨ha,hb⟩ := mem_filter.mp hj
  rw [card_image_of_injOn,card_product,(mem_powersetCard.mp ha).2,card_univ,Fintype.card_fin]
  rintro ⟨i,u⟩ hx ⟨j,v⟩ hy he
  have hm : i.val ≡ j.val [MOD d*h+1] := hb i (mem_product.mp hx).1 j (mem_product.mp hy).1
  have he' : i.val+d*u.val = j.val+d*v.val := congrArg Fin.val he
  have h₁ := Nat.ModEq.add_left_cancel hm (congrArg (· % (d*h+1)) he')
  have hu := Nat.mul_le_mul_left d (Nat.le_of_lt_succ u.isLt)
  have hv := Nat.mul_le_mul_left d (Nat.le_of_lt_succ v.isLt)
  unfold Nat.ModEq at h₁
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h₁
  exact Prod.ext (Fin.ext (by simp; omega)) (Fin.ext (Nat.eq_of_mul_eq_mul_left hd h₁))

theorem pastLabel_add {L i : ℕ} (hi : L ≤ i) (t : ℕ) :
    pastLabel L (i+t) ≡ 2^t*pastLabel L i + blockNumerator i t [MOD 2^L] := by
  induction t with
  | zero => simp [blockNumerator, Nat.ModEq]
  | succ t ih =>
    refine (pastLabel_succ (L := L) (show L ≤ i+t by omega)).trans ?_
    refine ((ih.mul_left 2).add_right _).trans (congrArg (· % (2^L)) ?_)
    simp only [blockNumerator,pow_succ,Nat.mul_zero,zero_add,Nat.add_zero]
    ring

theorem numerator_offset_bound (i t : ℕ) :
    blockNumerator i t ≤ 2^t * primeOffset i t := by
  induction t with
  | zero => simp [blockNumerator]
  | succ t ih =>
    have hs : primeOffset i t < primeOffset i (t+1) := (offset_mono i) (Nat.lt_succ_self t)
    let g := primeOffset i (t+1) - primeOffset i t
    have he : primeOffset i (t+1) = primeOffset i t + g := by unfold g; omega
    rw [offset_rec,pow_succ']
    change 2*blockNumerator i t + g ≤ _
    conv_rhs => rw [he,mul_add,mul_assoc]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ ih) (Nat.le_mul_of_pos_left _ (by positivity))

end RokickiConstant.GapCarry
