/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.GapPacketEdit

/-! # Centered residue excess forces edits to actual prime gaps -/

open Finset
namespace RokickiConstant.GapCarry

theorem gap_packet (b n L : ℕ) : ∑ j ∈ range L, (b : ℝ) * gaps (n+j) / 2^(j+1) =
    b * (blockNumerator n L : ℝ) / 2^L := by
  induction L with
  | zero => simp [blockNumerator]
  | succ L ih =>
    rw [Finset.sum_range_succ, ih, blockNumerator, pow_succ]
    unfold gaps
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    field_simp

theorem gap_signal (b n L : ℕ) :
    packetSignal gaps b n L = circleDist (cell b n L) := by
  have hd := Nat.mod_lt (b * blockNumerator n L) (by positivity : 0 < 2^L)
  let z : ℤ := 1 + (b * blockNumerator n L / 2^L : ℕ)
  have he : b * (blockNumerator n L : ℝ) / 2^L + cell b n L = z := by
    rw [cell, ← add_div, div_eq_iff (by positivity), mul_comm (z : ℝ)]
    have hm := Nat.mod_add_div (b * blockNumerator n L) (2^L)
    unfold z
    push_cast
    exact_mod_cast (show b * blockNumerator n L + carryResidue b n L =
      2^L * (1 + b * blockNumerator n L / 2^L) by
        rw [mul_add, mul_one]
        unfold carryResidue
        omega)
  rw [packetSignal, gap_packet]
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  refine le_antisymm ?_ (abs_nonneg _)
  rw [← circle_neg (cell b n L)]
  refine (circle_sub _ _).trans ?_
  rw [sub_neg_eq_add, he]
  simp [circleDist]

theorem primeEditLaw_proof : primeEditLaw := by
  intro h b N L K δ hb hd
  by_cases hn : N = 0
  · subst N
    simp [changes]
    positivity
  unfold centeredMean at hd
  simp_rw [← show ∀ n, packetSignal gaps b n L = circleDist ((carryResidue b n L : ℝ) / 2^L) from fun n ↦ gap_signal b n L] at hd
  have he := (le_div_iff₀ (by positivity : (0:ℝ) < N)).mp hd
  rw [add_mul, div_mul_cancel₀ _ (by positivity)] at he
  refine le_trans (le_sub_iff_add_le.mpr he) ?_
  rw [← sum_sub_distrib]
  refine (sum_le_sum (fun _ _ ↦ le_abs_self _)).trans ?_
  refine (packetEditLaw_proof gaps h b N L (fun _ ↦ K) hb).trans ?_
  refine (sum_le_sum (fun _ _ ↦ min_le_right _ _)).trans_eq ?_
  simp [changes, mul_add]

end RokickiConstant.GapCarry
