/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagCarryState

/-! # Charging equal pairs to bits after addition -/

open Finset Real
namespace RokickiConstant.MarkedMoments.Lag.Add

private def credit (a : ℕ) (c : ℤ) : ℤ := if a = 1 then c else 1-c

private theorem charge (y : ℝ) (d i a : ℕ) (ha : a ≤ 1)
    (hj : 0 ≤ carry y d (i+1) ∧ carry y d (i+1) ≤ 1) :
    (if rokickiDigit i = a ∧ rokickiDigit (i+d) = a then (1:ℤ) else 0) ≤
      (if bit y i = a then 1 else 0) + (credit a (carry y d i) - credit a (carry y d (i+1))) := by
  have := carry_step y d i
  have := bit_le y i
  have := rokickiDigit_le_one i
  have := rokickiDigit_le_one (i+d)
  unfold credit
  split_ifs <;> omega

theorem finiteLaw_proof : finiteLaw := by
  intro n d hb y he a ha
  let f := fun i ↦ credit a (carry y d i)
  have hs := sum_le_sum (s := Ico n (2*n)) fun i hi ↦ charge y d i a ha
    (regular hb he (i+1) (mem_Ico.mp hi).2)
  have hsub : lagCount n d a ≤
      #{i ∈ Ico n (2*n) | rokickiDigit i = a ∧ rokickiDigit (i+d) = a} := by
    refine card_le_card (filter_subset_filter _ fun i hi ↦ mem_Ico.mpr ?_)
    have := mem_Ico.mp hi
    omega
  have htel : ∑ i ∈ Ico n (2*n), (f i - f (i+1)) = f n - f (2*n) := by
    rw [sum_Ico_eq_sub _ (by omega : n ≤ 2*n),sum_range_sub' f,sum_range_sub' f]
    ring
  rw [sum_add_distrib, sum_boole, sum_boole, htel] at hs
  have hv : f n - f (2*n) ≤ 1 := by
    have := regular hb he n (by omega)
    have := regular hb he (2*n) le_rfl
    unfold f credit
    split <;> omega
  unfold occurrences
  omega

end RokickiConstant.MarkedMoments.Lag.Add

#print axioms RokickiConstant.MarkedMoments.Lag.Add.finiteLaw_proof
