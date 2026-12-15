/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeWordSlopeCapacity
import research.PrimeWordSlopeControlTargets

/-! # The unit-excess boundary and the effect of parity -/

open Finset
open scoped Classical
namespace RokickiConstant.MarkedMoments.Lag.Words.Loops

theorem reciprocalWitnessLaw_proof : reciprocalWitnessLaw := by
  intro k hk
  let v := 2+(k+1)*k
  have hm : 2 ≤ k+1 := by omega
  obtain ⟨z,hp,hq,h⟩ := slopePeakLaw_proof 1 (k+1) 1 1 k (k+1)
    (by decide) hm (by decide) (by decide) hk (by simp) hm
  simp only [Nat.sub_self,zero_mul,zero_add,mul_one,show 1+1-1 = (1:ℕ) by decide,
    sum_range_one] at hp hq h
  obtain ⟨ho,hc⟩ := h k hk le_rfl
  change slopeOpposite 1 (k+1) z k 0 1 1 v at ho
  have h₀ : word z k 0 = 0 := by
    have e₀ : z 0 = 0 := by
      unfold slopeWeight at hp
      rcases (show z 0 = 0 ∨ z 0 = 1 by omega) with h|h
      · exact h
      · rw [h] at hp
        norm_num at hp; omega
    have he (i : ℕ) (hi : i < k) : z i = 0 := by
      induction i with
      | zero => exact e₀
      | succ i ih =>
        have ex : z (0+i) = z (1+i) := congrFun ho.2.2.1 ⟨i,by omega⟩
        rw [zero_add,add_comm 1] at ex
        exact ex.symm.trans (ih (by omega))
    funext i
    simpa only [word,zero_add,Pi.zero_apply] using he i i.isLt
  have h₁ := ho.2.2.1.symm.trans h₀
  have hend := ho.2.2.2.2.1.symm.trans h₁
  have hv : 1 < v := by unfold v; omega
  have he : visits z k 0 1 1 v = ((Icc 0 v).image (word z k)).card := by
    have e : Icc 0 1 ∪ Icc 1 v = Icc 0 v := by ext; simp; omega
    rw [visits,e]
  refine ⟨z,v,hv,h₀,h₁,hend,hp,?_,?_⟩
  · rw [show v = 2+(k+1)*k from rfl,hq]
    omega
  · rw [← he]
    apply le_antisymm hc
    by_contra! hsmall
    have hf : slopeFeasible 1 (k+1) k 0 := ⟨z,0,1,1,v,ho,Nat.le_of_lt_succ hsmall⟩
    have hh := hf.bound (by decide) hm hk
    rw [show cornerCount 0 = 0 by decide,mul_zero] at hh
    omega

/-- For k=7, t=2 and m=4 the real square inequality allows equality,
but the integral bound excludes the nine-word list. -/
theorem quarterBoundary :
    4*(7+2) = 4*(2+1)^2 ∧ ¬ slopeFeasible 1 4 7 2 ∧ slopeFeasible 1 4 6 2 := by
  rw [reciprocalThreshold (by decide) (by decide),reciprocalThreshold (by decide) (by decide)]
  decide

end RokickiConstant.MarkedMoments.Lag.Words.Loops

open RokickiConstant.MarkedMoments.Lag.Words.Loops
#print axioms reciprocalWitnessLaw_proof
#print axioms quarterBoundary
