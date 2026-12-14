/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.GapOrbit

/-! # Binary orbit geometry and computable residue thresholds -/

open Finset
namespace RokickiConstant.GapCarry

noncomputable def distAt (b n : ℕ) := circleDist (phase b n)

theorem distAt_bounds (b n : ℕ) : 0 ≤ distAt b n ∧ distAt b n ≤ 1/2 :=
  ⟨abs_nonneg _, abs_sub_round _⟩

theorem distAt_eq (b n : ℕ) :
    distAt b n = min (suffix b n) (1-suffix b n) := abs_sub_round_eq_min _

theorem switch_dist {b n : ℕ} (h : switch b n) : 1/4 ≤ distAt b n := by
  rw [distAt_eq]
  exact le_min h.1 (by linarith [h.2])

theorem nonswitch_dist {b n : ℕ} (h : ¬switch b n) : distAt b n ≤ 1/4 := by
  rw [distAt_eq]
  by_cases hu : suffix b n < 1/4
  · exact min_le_of_left_le hu.le
  have hl : 3/4 ≤ suffix b n := le_of_not_gt fun hh ↦ h ⟨not_lt.mp hu, hh⟩
  exact min_le_of_right_le (by linarith)

theorem distAt_step (b n : ℕ) :
    distAt b (n+1) = min (2*distAt b n) (1-2*distAt b n) := by
  have hl : 0 ≤ suffix b n := Int.fract_nonneg _
  have hu : suffix b n < 1 := Int.fract_lt_one _
  have h : suffix b (n+1) = Int.fract (2 * suffix b n) := by
    change Int.fract (phase b (n+1)) = Int.fract (2 * Int.fract (phase b n))
    rw [show phase b (n+1) = 2 * phase b n by unfold phase; rw [pow_succ]; ring,
      ← Int.self_sub_floor (phase b n), mul_sub, ← Int.cast_ofNat (R := ℝ) (n := 2),
      ← Int.cast_mul, Int.fract_sub_intCast]
  rw [distAt_eq, distAt_eq, h]
  by_cases ht : 2*suffix b n < 1
  · rw [Int.fract_eq_self.mpr ⟨by positivity, ht⟩,
      min_eq_left (show suffix b n ≤ 1-suffix b n by linarith)]
  · rw [← Int.fract_sub_one (2 * suffix b n),
      Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩,
      min_eq_right (show 1-suffix b n ≤ suffix b n by linarith), min_comm]
    congr 1 <;> ring

/-- The finite test uses only integer arithmetic. -/
def hit (q b n L : ℕ) : Prop :=
  2^L ≤ q * min (carryResidue b n L) (2^L - carryResidue b n L)

noncomputable instance (q b n L : ℕ) : Decidable (hit q b n L) := by unfold hit; infer_instance

theorem hit_iff (q b n L : ℕ) (hq : 0 < q) :
    hit q b n L ↔ 1 / (q : ℝ) ≤ circleDist (cell b n L) := by
  have he : circleDist (cell b n L) =
      (min (carryResidue b n L) (2^L - carryResidue b n L) : ℕ) / (2^L : ℕ) := by
    rw [cell, ← Nat.cast_ofNat (R := ℝ) (n := 2), ← Nat.cast_pow, circleDist,
      abs_sub_round_div_natCast_eq]
    have h : carryResidue b n L ≤ 2^L := Nat.sub_le _ _
    rcases h.eq_or_lt with h | h
    · simp [h]
    · rw [Nat.mod_eq_of_lt h]
  rw [he, div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm _ (q : ℝ)]
  unfold hit
  norm_cast

end RokickiConstant.GapCarry
