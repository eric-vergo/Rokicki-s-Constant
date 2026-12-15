/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeWordLoopBranch

/-! # Word count from opposite signed returns in any binary stream -/

open Finset
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Words.Loops

theorem of_interval {z : ℕ → Fin 2} {I : Finset ℕ} {j x y : ℕ} (h : x < y)
    (he : word z j x = word z j y) (hi : Icc x y ⊆ I) :
    ∃ A : Walk z I j, A.state 0 = word z j x ∧
      A.total = ∑ i ∈ range (y-x), weight z (x+i) := by
  obtain ⟨A,_,ha,ht⟩ := close (z := z) (I := I) (j := j) (fun i ↦ x+i) (y-x) (by omega)
    (fun i hlt ↦ hi (mem_Icc.mpr (by omega))) (fun _ _ ↦ rfl)
    (by rw [Nat.add_sub_of_le h.le]; exact he.symm)
  exact ⟨A,ha,ht⟩

private theorem count_bound {p : ℕ → ℕ} {k t : ℕ} (h₀ : 0 < p 0) (hk : p k ≤ k+t)
    (hg : ∀ j < k, p j < p (j+1) ∧
      (0 < j → p (j+1) ≤ p j + 1 → ∀ s : ℕ, p j ≤ j+s → 2*j < s^2)) :
    2*k ≤ t^2+1 := by
  have hs (i : ℕ) (hi : i ≤ k) : i < p i ∧ 2*i ≤ (p i-i)^2+1 := by
    induction i with
    | zero => exact ⟨h₀, by omega⟩
    | succ i ih =>
      obtain ⟨hp,hq⟩ := ih (by omega)
      obtain ⟨hl,hu⟩ := hg i hi
      refine ⟨by omega,?_⟩
      by_cases he : p (i+1) ≤ p i + 1
      · have h : 2*i < (p (i+1) - (i+1))^2 := by
          by_cases hi₀ : 0 < i
          · exact hu hi₀ he _ (by omega)
          · have h₁ : 0 < p (i+1) - (i+1) := by omega
            have := pow_pos h₁ 2
            omega
        omega
      · have hxy : (p i-i)+1 ≤ p (i+1)-(i+1) := by omega
        have hx : 1 ≤ p i-i := by omega
        have hh := Nat.pow_le_pow_left hxy 2
        nlinarith only [hh,hq,hx]
  exact (hs k le_rfl).2.trans (Nat.add_le_add (Nat.pow_le_pow_left (by omega) _) le_rfl)

theorem sharpBinaryLoopLaw_proof : sharpBinaryLoopLaw := by
  intro z k t _ S hS x y u v hxy huv ex exu eu hx hu hp hq
  let I := Icc x y ∪ Icc u v
  have hs : I.image (word z k) ⊆ S := by
    intro w hw
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
    exact (mem_union.mp hi).elim (hx i) (hu i)
  have h₀ : 0 < count z I 0 := card_pos.mpr
    ((show I.Nonempty from ⟨x,mem_union_left _ (mem_Icc.mpr ⟨le_rfl,hxy.le⟩)⟩).image _)
  refine count_bound (p := count z I) h₀ ((card_le_card hs).trans hS) ?_
  intro j hj
  have pr {a b : ℕ} (e : word z k a = word z k b) :
      word z j a = word z j b := funext fun i ↦ congrFun e (i.castLE hj.le)
  obtain ⟨A,ea,ha⟩ := of_interval (I := I) hxy (pr ex) subset_union_left
  obtain ⟨C,ec,hc⟩ := of_interval (I := I) huv (pr eu) subset_union_right
  exact sharp_growth (A := A) (C := C) (by rw [ea,ec,pr exu])
    (by rwa [ha]) (by rwa [hc])

theorem binaryLoopLaw_proof : binaryLoopLaw := by
  intro z k t hk S hS x y u v hxy huv ex exu eu hx hu hp hq
  have := sharpBinaryLoopLaw_proof z k t hk S hS x y u v hxy huv ex exu eu hx hu hp hq
  omega

end RokickiConstant.MarkedMoments.Lag.Words.Loops

#print axioms RokickiConstant.MarkedMoments.Lag.Words.Loops.binaryLoopLaw_proof
#print axioms RokickiConstant.MarkedMoments.Lag.Words.Loops.sharpBinaryLoopLaw_proof
