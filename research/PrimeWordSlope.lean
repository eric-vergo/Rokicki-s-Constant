/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeWordSlopeBranch

/-! # Binary return bounds for any rational slope strictly between zero and one -/

open Finset
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Words.Loops

theorem slopeInterval {z : ℕ → Fin 2} {I : Finset ℕ} {j x y : ℕ}
    (a m : ℕ) (h : x < y) (he : word z j x = word z j y) (hi : Icc x y ⊆ I) :
    ∃ A : Walk z I j, A.state 0 = word z j x ∧
      A.score a m = 2 * ∑ i ∈ range (y-x), slopeWeight a m z (x+i) := by
  obtain ⟨A,hl,ha,ht⟩ := close (z := z) (I := I) (j := j) (fun i ↦ x+i) (y-x) (by omega)
    (fun i hlt ↦ hi (mem_Icc.mpr (by omega))) (fun _ _ ↦ rfl)
    (by rw [Nat.add_sub_of_le h.le]; exact he.symm)
  refine ⟨A,ha,?_⟩
  rw [Walk.score,ht,hl]
  exact Walk.scaledSlopeSum a m _ z (fun i ↦ x+i)

private theorem slopeCount {p : ℕ → ℕ} {m k t : ℕ} (hm : 2 ≤ m)
    (h₀ : 0 < p 0) (hk : p k ≤ k+t)
    (hg : ∀ j < k, p j < p (j+1) ∧ (0 < j → p (j+1) ≤ p j + 1 →
      ∀ s : ℕ, p j ≤ j+s → j+1+s ≤ m*cornerCount s)) :
    k+t ≤ m*cornerCount t := by
  have H (j : ℕ) (hj : j ≤ k) :
      j < p j ∧ ∀ s : ℕ, p j ≤ j+s → j+s ≤ m*cornerCount s := by
    induction j with
    | zero =>
      refine ⟨h₀,fun s hs ↦ floorSlopeExtend hm (s := 1) ?_ (by omega)⟩
      norm_num [cornerCount]
      omega
    | succ j ih =>
      obtain ⟨hi,hb⟩ := ih (by omega)
      obtain ⟨hl,hu⟩ := hg j hj
      refine ⟨by omega,fun s hs ↦ ?_⟩
      by_cases he : p (j+1) ≤ p j + 1
      · by_cases hj₀ : 0 < j
        · exact hu hj₀ he s (by omega)
        · refine floorSlopeExtend hm (s := 1) ?_ (by omega)
          norm_num [cornerCount]
          omega
      · have h := floorSlopeStep hm (hb (s-1) (by omega))
        rw [Nat.sub_add_cancel (by omega : 1 ≤ s)] at h
        omega
  exact (H k le_rfl).2 t hk

theorem floorSlopeLoopLaw_proof : floorSlopeLoopLaw := by
  intro a m ha ham z k t _ S hS x y u v hxy huv ex exu eu hx hu hp hq
  have hm : 2 ≤ m := by omega
  let I := Icc x y ∪ Icc u v
  have hs : I.image (word z k) ⊆ S := by
    intro w hw
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
    exact (mem_union.mp hi).elim (hx i) (hu i)
  have h₀ : 0 < count z I 0 := card_pos.mpr
    ((show I.Nonempty from ⟨x,mem_union_left _ (mem_Icc.mpr ⟨le_rfl,hxy.le⟩)⟩).image _)
  refine slopeCount (p := count z I) hm h₀ ((card_le_card hs).trans hS) ?_
  intro j hj
  have pr {r s : ℕ} (e : word z k r = word z k s) :
      word z j r = word z j s := funext fun i ↦ congrFun e (i.castLE hj.le)
  obtain ⟨A,ea,hA⟩ := slopeInterval (I := I) a m hxy (pr ex) subset_union_left
  obtain ⟨C,ec,hC⟩ := slopeInterval (I := I) a m huv (pr eu) subset_union_right
  exact floorSlopeGrowth (a := a) (A := A) (C := C) hm (by rw [ea,ec,pr exu])
    (by rw [hA]; omega) (by rw [hC]; omega)

theorem slopeLoopLaw_proof : slopeLoopLaw := by
  intro a m ha ham z k t hk S hS x y u v hxy huv ex exu eu hx hu hp hq
  exact cornerCount_relax (floorSlopeLoopLaw_proof a m ha ham z k t hk S hS x y u v
    hxy huv ex exu eu hx hu hp hq)

end RokickiConstant.MarkedMoments.Lag.Words.Loops

#print axioms RokickiConstant.MarkedMoments.Lag.Words.Loops.slopeLoopLaw_proof
#print axioms RokickiConstant.MarkedMoments.Lag.Words.Loops.floorSlopeLoopLaw_proof
