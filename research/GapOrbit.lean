/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.GapSwitchTargets

/-! # A finite packet approximates the binary orbit in circle distance -/

open Filter Topology Finset
namespace RokickiConstant.GapCarry
open ErdosTailOrbit ErdosPrimeSeries

noncomputable def phase (b n : ℕ) : ℝ := 2^n * (b * primeSeries)
noncomputable def cell (b n L : ℕ) : ℝ := (carryResidue b n L : ℝ) / 2^L
noncomputable def cost (b n L : ℕ) : ℝ := b * gapTail (n+L) / 2^L

theorem cost_nonneg (b n L : ℕ) : 0 ≤ cost b n L :=
  div_nonneg (mul_nonneg (by positivity) (gapTail_positive _).le) (by positivity)

theorem sum_cost (b N L : ℕ) : ∑ n ∈ Ico N (2*N), cost b n L = budget b N L := by
  simp_rw [cost, ← sum_div, ← mul_sum, sum_terminal, budget]

theorem phase_cell (b n L : ℕ) :
    ∃ z : ℤ, cell b n L + phase b n = z + cost b n L := by
  let t := b * blockNumerator n L / 2^L
  refine ⟨(t : ℤ) + 1 + b * ((primePrefix n : ℤ) + allPrime n), ?_⟩
  rw [cell, phase, cost, mul_left_comm, two_pow_mul_primeSeries]
  push_cast
  have h := residue_identity b n L
  rw [gapTail_eq n] at h
  unfold allPrime t
  field_simp
  linarith

private theorem circle_le {x y u : ℝ} {z : ℤ} (he : x+y = z+u) (hu : 0 ≤ u) :
    circleDist x ≤ u + circleDist y := by
  refine (round_le x (z - round y)).trans ?_
  rw [Int.cast_sub, show x - (z - (round y : ℝ)) = u - (y - round y) by linarith]
  exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg hu]; rfl)

theorem orbit_error (b n L : ℕ) :
    |circleDist (cell b n L) - circleDist (phase b n)| ≤ cost b n L := by
  obtain ⟨z, hz⟩ := phase_cell b n L
  have hp := cost_nonneg b n L
  rw [abs_le]
  constructor <;> linarith [circle_le hz hp, circle_le ((add_comm _ _).trans hz) hp]

theorem orbit_mean_error (b N L : ℕ) :
    |centeredMean b N L - binaryMean b N| ≤ budget b N L / N := by
  rw [centeredMean, binaryMean, ← sub_div, abs_div, abs_of_nonneg (a := (N : ℝ)) (Nat.cast_nonneg N),
    ← sum_sub_distrib, ← sum_cost]
  exact div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun n _ ↦ orbit_error b n L)) (Nat.cast_nonneg _)

theorem orbitMeanLaw_proof : orbitMeanLaw := by
  intro b L hL hD
  have ht := ((shellTailLaw_proof L hL).mul hD).const_mul (b : ℝ)
  rw [mul_zero, mul_zero] at ht
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ht
  filter_upwards [eventually_gt_atTop 1] with n hn
  rw [Real.norm_eq_abs]
  refine (orbit_mean_error b n (L n)).trans_eq ?_
  have hp := Real.log_pos (show 1 < (n : ℝ) by exact_mod_cast hn)
  unfold budget
  field_simp

end RokickiConstant.GapCarry
