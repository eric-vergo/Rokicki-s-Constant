/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeWordLoopBinary
import research.PrimeWordLoopTargets

/-! # Signed closed walks through actual prime words -/

open Finset
namespace RokickiConstant.MarkedMoments.Lag.Words

private noncomputable def digits (i : ℕ) : Fin 2 :=
  ⟨Real.rokickiDigit i,Nat.lt_succ_of_le (Real.rokickiDigit_le_one _)⟩

private theorem sum_eq {x y : ℕ} (h : x < y) :
    ((∑ i ∈ range (y-x), Loops.weight digits (x+i) : ℤ) : ℝ) =
      Switch.lead y - Switch.lead x := by
  have hw (i : ℕ) : (Loops.weight digits i : ℝ) = raceSign i := by
    simp only [Loops.weight,Loops.valDigit,digits,raceSign,Real.rokickiDigit,oddPrime]
    split <;> simp_all
  rw [Int.cast_sum]
  simp only [hw]
  have hs := sum_range_add raceSign x (y-x)
  rw [Nat.add_sub_of_le h.le] at hs
  unfold Switch.lead
  exact eq_sub_of_add_eq (by rw [add_comm]; exact hs.symm)

theorem sharpLoopLaw_proof : sharpLoopLaw := by
  intro k t hk S hS x y u v hxy huv ex exu eu hx hu hp hq
  refine Loops.sharpBinaryLoopLaw_proof digits k t hk S hS x y u v hxy huv ex exu eu hx hu ?_ ?_
  · have h := sub_pos.mpr hp
    rw [← sum_eq hxy] at h
    exact_mod_cast h
  · have h := sub_neg.mpr hq
    rw [← sum_eq huv] at h
    exact_mod_cast h

theorem loopLaw_proof : loopLaw := by
  intro k t hk S hS x y u v hxy huv ex exu eu hx hu hp hq
  have := sharpLoopLaw_proof k t hk S hS x y u v hxy huv ex exu eu hx hu hp hq
  omega

end RokickiConstant.MarkedMoments.Lag.Words

#print axioms RokickiConstant.MarkedMoments.Lag.Words.loopLaw_proof
#print axioms RokickiConstant.MarkedMoments.Lag.Words.sharpLoopLaw_proof
