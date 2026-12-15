/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.TwoSquarePacking
import research.TwoSquareDirectionTargets

/-! # Unbounded parity discrepancy and irrationality in every integer base -/

open Finset Function Filter Topology
namespace RokickiConstant.TwoSquare

theorem count_at_double (n : ℕ) :
    (∑ k ∈ range (Nat.sumTwoSqCount (2*n)), ((Nat.sumTwoSq k % 2 : ℕ) : ℝ)) =
      B (2*n) - B n := by
  have e := Nat.sum_mod_two_add_count n
  rw [← Nat.sum_range_count_nth Nat.IsSumTwoSq (· % 2) (2*n+1)] at e
  rw [eq_sub_iff_add_eq]
  unfold B Nat.sumTwoSqCount Nat.sumTwoSq
  exact_mod_cast e

private theorem prohibit_fast {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ n : ℕ, 2*B n ≤ B (2*n) + 2*C) : False := by
  have ht : Tendsto B atTop atTop :=
    tendsto_natCast_atTop_atTop.comp Nat.tendsto_sumTwoSqCount_atTop
  obtain ⟨m,hm⟩ := (ht.eventually_ge_atTop (2*C+1)).exists
  have hl (k : ℕ) : (2:ℝ)^k + 2*C ≤ B (2^k*m) := by
    induction k with
    | zero => simpa [add_comm] using hm
    | succ k ih =>
      rw [show 2^(k+1)*m = 2*(2^k*m) by ring,pow_succ]
      linarith [h (2^k*m)]
  exact prohibit_dense m fun k ↦ by linarith [hl k]

theorem parityDirectionLaw_proof : parityDirectionLaw := by
  intro c C
  by_contra h
  push Not at h
  by_cases hc : c < 1/2
  · refine prohibit_slow (α := 1-c) (C := |C|) (by linarith) (abs_nonneg C) ?_
    intro n
    have he := h n
    simp only [ite_eq_left hc,count_at_double,not_lt] at he
    change (B (2*n) - B n) - c*B (2*n) ≤ C at he
    linarith [le_abs_self C]
  · refine prohibit_fast (abs_nonneg C) ?_
    intro n
    have he := h n
    simp only [ite_eq_right hc,count_at_double,not_lt] at he
    change -C ≤ (B (2*n) - B n) - c*B (2*n) at he
    have hp : 0 ≤ B (2*n) := by unfold B; positivity
    nlinarith [le_abs_self C]

theorem parityDiscrepancyLaw_proof : parityDiscrepancyLaw := by
  intro c C
  obtain ⟨n,hn⟩ := parityDirectionLaw_proof c C
  refine ⟨Nat.sumTwoSqCount (2*n),?_⟩
  dsimp only at hn
  split at hn
  · exact hn.trans_le (le_abs_self _)
  · exact (lt_neg.mp hn).trans_le (neg_le_abs _)

theorem parityAperiodicLaw_proof : parityAperiodicLaw := by
  intro P hp h
  have he : EventuallyPeriodic (fun k ↦ ((Nat.sumTwoSq k % 2 : ℕ) : ℤ)) P :=
    h.mono fun k hk ↦ by simp only [hk]
  obtain ⟨c,C,hc⟩ := he.exists_abs_sum_sub_mul_le hp
  obtain ⟨K,hK⟩ := parityDiscrepancyLaw_proof c C
  exact hK.not_ge (by simpa only [Int.cast_natCast] using hc K)

theorem parityIrrationalLaw_proof : parityIrrationalLaw := by
  intro b hb
  exact irrational_tsum_div_pow (d := fun k ↦ Nat.sumTwoSq k % 2) hb
    (fun _ ↦ (Nat.mod_lt _ Nat.two_pos).trans_le hb)
    parityAperiodicLaw_proof

end RokickiConstant.TwoSquare

#print axioms RokickiConstant.TwoSquare.parityDirectionLaw_proof
#print axioms RokickiConstant.TwoSquare.parityDiscrepancyLaw_proof
#print axioms RokickiConstant.TwoSquare.parityAperiodicLaw_proof
#print axioms RokickiConstant.TwoSquare.parityIrrationalLaw_proof
