/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.MixedLayerTargets

/-! # A coordinate separating points on each determinant layer -/

open Finset
namespace RokickiConstant.MixedPower

theorem radius_bounds {v : ℤ × ℤ} {R : ℕ} (hv : radius v ≤ R) :
    v.1.natAbs ≤ R ∧ v.2.natAbs ≤ R := max_le_iff.mp hv

theorem shortest_vector {F : Finset (ℤ × ℤ)} (hn : 1 < F.card) :
    ∃ a ∈ F, ∃ b ∈ F, a ≠ b ∧ ∀ v ∈ F, ∀ w ∈ F, v ≠ w →
      radius (a-b) ≤ radius (v-w) := by
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp hn
  obtain ⟨⟨u,v⟩,h,hmin⟩ := exists_min_image F.offDiag (fun p ↦ radius (p.1-p.2))
    ⟨(a,b),mem_offDiag.mpr ⟨ha,hb,hab⟩⟩
  obtain ⟨hu,hv,hne⟩ := mem_offDiag.mp h
  exact ⟨u,hu,v,hv,hne,fun x hx y hy hxy ↦ hmin (x,y) (mem_offDiag.mpr ⟨hx,hy,hxy⟩)⟩

theorem radius_sub_pos {v w : ℤ × ℤ} (h : v ≠ w) : 0 < radius (v-w) := by
  simp only [radius,Prod.fst_sub,Prod.snd_sub]
  by_contra! hh
  exact h (Prod.ext (by omega) (by omega))

theorem radius_sub_le {v w : ℤ × ℤ} {k : ℕ} (hv : radius v ≤ k) (hw : radius w ≤ k) :
    radius (v-w) ≤ 2*k := by
  simp only [radius,Prod.fst_sub,Prod.snd_sub] at *
  omega

def mainCoord (d v : ℤ × ℤ) : ℤ :=
  if d.2.natAbs ≤ d.1.natAbs then v.1 else v.2

theorem mainCoord_le {k : ℕ} {v : ℤ × ℤ} (d : ℤ × ℤ) (hv : radius v ≤ k) :
    (mainCoord d v).natAbs ≤ k := by
  unfold mainCoord
  split
  · exact (radius_bounds hv).1
  · exact (radius_bounds hv).2

theorem mainCoord_eq {d v w : ℤ × ℤ} (hd : 0 < radius d)
    (he : cross d v = cross d w) :
    (mainCoord d v - mainCoord d w).natAbs = radius (v-w) := by
  have hc : d.1*(v.2-w.2) = (v.1-w.1)*d.2 := by
    unfold cross at he
    linear_combination he
  have ha := congrArg Int.natAbs hc
  rw [Int.natAbs_mul,Int.natAbs_mul] at ha
  simp only [radius,Prod.fst_sub,Prod.snd_sub,mainCoord] at hd ⊢
  split
  · apply (max_eq_left _).symm
    apply Nat.le_of_mul_le_mul_left _ (show 0 < d.1.natAbs by omega)
    rw [ha,mul_comm d.1.natAbs]
    exact Nat.mul_le_mul_left _ (by omega)
  · apply (max_eq_right _).symm
    apply Nat.le_of_mul_le_mul_right _ (show 0 < d.2.natAbs by omega)
    rw [← ha,mul_comm (v.2-w.2).natAbs]
    exact Nat.mul_le_mul_right _ (by omega)

/-- Shift the interval [-M,M] to start at zero, then partition into bins
of length b. -/
def layerBin (M b : ℕ) (x : ℤ) : ℕ := (x+M).toNat / b

theorem layerBin_mem {M b : ℕ} {x : ℤ} (hx : x.natAbs ≤ M) :
    layerBin M b x ∈ range (2*M/b+1) :=
  mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))

theorem layerBin_close {M b : ℕ} {x y : ℤ} (hb : 0 < b) (hx : x.natAbs ≤ M)
    (hy : y.natAbs ≤ M) (he : layerBin M b x = layerBin M b y) : (x-y).natAbs < b := by
  unfold layerBin at he
  have hx' := Nat.mod_add_div (x+M).toNat b
  have hy' := Nat.mod_add_div (y+M).toNat b
  rw [he] at hx'
  have := Nat.mod_lt (x+M).toNat hb
  have := Nat.mod_lt (y+M).toNat hb
  omega

theorem axis_inj {k : ℕ} {d v w : ℤ × ℤ} (hd : 0 < radius d)
    (hv : radius v ≤ k) (hw : radius w ≤ k)
    (hmin : v ≠ w → radius d ≤ radius (v-w))
    (he : cross d v = cross d w)
    (hbin : layerBin k (radius d) (mainCoord d v) = layerBin k (radius d) (mainCoord d w)) :
    v = w := by
  have hh := layerBin_close hd (mainCoord_le d hv) (mainCoord_le d hw) hbin
  rw [mainCoord_eq hd he] at hh
  exact not_ne_iff.mp fun h ↦ hh.not_ge (hmin h)

end RokickiConstant.MixedPower
