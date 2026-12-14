/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.FiniteMomentObstructionTargets

/-! # A signed layout distribution cancelling every prescribed finite set of low moments -/

open Finset

namespace RokickiConstant.MarkedMoments

private theorem layout_moment {K k : ℕ} (hk : k ≤ K + 1) :
    moment (K + 2) (layoutWeight K) 1 k =
      (-1 : ℝ) ^ k * (K + 1).choose k * (-1 + 1 : ℝ) ^ (K + 1 - k) := by
  unfold moment layoutWeight
  rw [show K + 2 = k + (K + 1 - k + 1) by omega, sum_range_add,
    sum_eq_zero (fun d hd => by simp [Nat.choose_eq_zero_of_lt (mem_range.mp hd)]),
    zero_add, add_pow, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have hc : ((K + 1).choose (k + i) : ℝ) * (k + i).choose k =
      (K + 1).choose k * ((K + 1 - k).choose i : ℝ) := by
    exact_mod_cast (by simpa using Nat.choose_mul (n := K + 1) (Nat.le_add_right k i))
  simp only [pow_add, one_pow, mul_one]
  linear_combination (-1 : ℝ) ^ k * (-1) ^ i * hc

/-- A nonzero adjacent coefficient with vanishing moments through order K. -/
theorem finiteObstructionLaw_proof : finiteObstructionLaw := by
  intro K
  refine ⟨by simp [layoutWeight], ?_, ?_⟩
  · intro k hk
    rw [layout_moment (by omega), neg_add_cancel, zero_pow (by omega), mul_zero]
  · simp [layout_moment (K := K) (k := K + 1) le_rfl]

#print axioms finiteObstructionLaw_proof

end RokickiConstant.MarkedMoments
