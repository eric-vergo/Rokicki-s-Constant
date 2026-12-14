/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.GapCarryMeanTargets

/-! # Positive residues and an exact sum over all terminal tails -/

open Finset
namespace RokickiConstant.GapCarry
open ErdosTailOrbit ErdosPrimeSeries

theorem gapTail_positive (n : ℕ) : 0 < gapTail n := by
  have hn : 0 ≤ gapTail (n+1) := tsum_nonneg fun j ↦ by positivity
  have hg := Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self n)
  have hc : (Nat.nth Nat.Prime n : ℝ) < Nat.nth Nat.Prime (n+1) := by exact_mod_cast hg
  linarith [gapTail_succ n]

theorem residue_bounds (b n L : ℕ) :
    0 < (carryResidue b n L : ℝ) ∧ (carryResidue b n L : ℝ) ≤ 2^L := by
  unfold carryResidue
  constructor
  · exact_mod_cast Nat.sub_pos_of_lt (Nat.mod_lt _ (by positivity))
  · exact_mod_cast Nat.sub_le _ _

theorem residue_identity (b n L : ℕ) :
    (b : ℝ) * gapTail (n+L) - carryResidue b n L =
      2^L * (b * gapTail n - ((b * blockNumerator n L / 2^L : ℕ) : ℝ) - 1) := by
  have hm := Nat.mod_add_div (b * blockNumerator n L) (2^L)
  have hd := Nat.mod_lt (b * blockNumerator n L) (by positivity : 0 < 2^L)
  have he : (carryResidue b n L : ℝ) + b * (blockNumerator n L : ℝ) =
      2^L + 2^L * ((b * blockNumerator n L / 2^L : ℕ) : ℝ) := by
    exact_mod_cast (show carryResidue b n L + b * blockNumerator n L =
      2^L + 2^L * (b * blockNumerator n L / 2^L) by unfold carryResidue; omega)
  linear_combination (b : ℝ) * (blockNumerator_add_gapTail n L) - he

theorem residue_le_terminal {q : ℚ} (h : (q : ℝ) = primeSeries) (n L : ℕ) :
    (carryResidue q.den n L : ℝ) ≤ q.den * gapTail (n+L) := by
  obtain ⟨z, hz⟩ := integral_gapTail h n
  have he := residue_identity q.den n L
  rw [hz] at he
  let k := q.den * blockNumerator n L / 2^L
  have hk : (k : ℤ) < z := by
    by_contra! hn
    have h' : (z : ℝ) ≤ (k : ℝ) := by exact_mod_cast hn
    have hp := mul_pos (show 0 < (q.den : ℝ) by exact_mod_cast q.pos) (gapTail_positive (n+L))
    have hs := mul_le_mul_of_nonneg_left h' (by positivity : (0 : ℝ) ≤ 2^L)
    unfold k at hs
    linarith [(residue_bounds q.den n L).2]
  have hh : (k : ℝ) + 1 ≤ z := by exact_mod_cast (show (k : ℤ) + 1 ≤ z by omega)
  apply sub_nonneg.mp
  rw [he]
  exact mul_nonneg (by positivity) (by unfold k at hh; linarith)

theorem sum_terminal (N L : ℕ) :
    ∑ n ∈ Ico N (2*N), gapTail (n+L) = primeTail (2*N+L) - primeTail (N+L) := by
  let T (n : ℕ) := primeTail (n+L)
  have ht (n) : gapTail (n+L) = T (n+1) - T n := by
    unfold T
    rw [Nat.add_right_comm n 1 L, primeTail_succ, gapTail_eq]
    ring
  simp_rw [ht]
  rw [sum_Ico_eq_sub _ (by omega), sum_range_sub, sum_range_sub, sub_sub_sub_cancel_right]

theorem meanCarryLaw_proof : meanCarryLaw := by
  intro q h N L
  rw [← sum_terminal, mul_sum]
  exact sum_le_sum fun n _ ↦ residue_le_terminal h n L

end RokickiConstant.GapCarry
