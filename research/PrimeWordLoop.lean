/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeWordLoopBranch

/-! # Opposite signed returns force more than linear word count -/

open Finset
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Words.Loops

private theorem of_interval {I : Finset ℕ} {j x y : ℕ} (h : x < y)
    (he : primeBlock j x = primeBlock j y) (hi : Icc x y ⊆ I) :
    ∃ A : Walk I j, A.state 0 = primeBlock j x ∧
      (A.total : ℝ) = Switch.lead y - Switch.lead x := by
  obtain ⟨A,_,ha,ht⟩ := close (I := I) (j := j) (fun i ↦ x+i) (y-x) (by omega)
    (fun i hlt ↦ hi (mem_Icc.mpr (by omega))) (fun _ _ ↦ rfl)
    (by rw [Nat.add_sub_of_le h.le]; exact he.symm)
  refine ⟨A,ha,?_⟩
  have hw (i : ℕ) : (weight i : ℝ) = raceSign i := by
    unfold weight raceSign Real.rokickiDigit oddPrime
    split <;> simp
  rw [ht,Int.cast_sum]
  simp only [hw]
  have hs := sum_range_add raceSign x (y-x)
  rw [Nat.add_sub_of_le h.le] at hs
  unfold Switch.lead
  exact eq_sub_of_add_eq (by rw [add_comm]; exact hs.symm)

private theorem count_bound {p : ℕ → ℕ} {k t : ℕ} (h₀ : 0 < p 0) (hk : p k ≤ k+t)
    (hg : ∀ j < k, p j < p (j+1) ∧
      (0 < j → p (j+1) ≤ p j + 1 → ∀ s : ℕ, p j ≤ j+s → j < 2*s^2)) : k ≤ 2*t^2+t := by
  have h₁ (i : ℕ) (hi : i ≤ k) : i < p i := by
    induction i with
    | zero => exact h₀
    | succ i ih => have := ih (by omega); have := (hg i hi).1; omega
  have h₂ (j : ℕ) (hj : j ≤ k) : p j ≤ j+t := by
    have hv (n : ℕ) (hn : j ≤ n) (hm : n ≤ k) : p j + n ≤ p n + j := by
      induction n, hn using Nat.le_induction with
      | base => omega
      | succ n hn ih => have := ih (by omega); have := (hg n hm).1; omega
    have := hv k hj le_rfl
    omega
  by_contra! hn
  have ht : 0 < t := by have := h₁ k le_rfl; omega
  have h₃ (i : ℕ) (hi : 2*t^2 ≤ i) (he : i ≤ k) : 2*i < p i + 2*t^2 := by
    induction i, hi using Nat.le_induction with
    | base => have := h₁ _ he; omega
    | succ i hi ih =>
      have := ih (by omega)
      have hg' : p i + 1 < p (i+1) := by
        by_contra! h
        exact hi.not_gt ((hg i he).2 (by have : 0 < t^2 := (by positivity); omega)
          h t (h₂ i (by omega)))
      omega
  have := h₃ k (by omega) le_rfl
  omega

end RokickiConstant.MarkedMoments.Lag.Words.Loops

namespace RokickiConstant.MarkedMoments.Lag.Words

theorem loopLaw_proof : loopLaw := by
  intro k t _ S hS x y u v hxy huv ex exu eu hx hu hp hq
  let I := Icc x y ∪ Icc u v
  have hs : I.image (primeBlock k) ⊆ S := by
    intro w hw
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
    exact (mem_union.mp hi).elim (hx i) (hu i)
  have h₀ : 0 < Loops.count I 0 := card_pos.mpr
    ((show I.Nonempty from ⟨x,mem_union_left _ (mem_Icc.mpr ⟨le_rfl,hxy.le⟩)⟩).image _)
  refine Loops.count_bound (p := Loops.count I) h₀ ((card_le_card hs).trans hS) ?_
  intro j hj
  have pr {a b : ℕ} (e : primeBlock k a = primeBlock k b) :
      primeBlock j a = primeBlock j b := funext fun i ↦ congrFun e (i.castLE hj.le)
  obtain ⟨A,ea,ha⟩ := Loops.of_interval (I := I) hxy (pr ex) subset_union_left
  obtain ⟨C,ec,hc⟩ := Loops.of_interval (I := I) huv (pr eu) subset_union_right
  have hA : (0:ℝ) < A.total := by rw [ha]; exact sub_pos.mpr hp
  have hC : (C.total : ℝ) < 0 := by rw [hc]; exact sub_neg.mpr hq
  exact Loops.growth (A := A) (C := C) (by rw [ea,ec,pr exu])
    (by exact_mod_cast hA) (by exact_mod_cast hC)

end RokickiConstant.MarkedMoments.Lag.Words

#print axioms RokickiConstant.MarkedMoments.Lag.Words.loopLaw_proof
