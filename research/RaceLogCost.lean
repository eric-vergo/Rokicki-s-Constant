/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.RaceLogTargets
import research.MassFloor

/-! # Logarithmic majorant for the prime-shell projection cost -/

open Finset Filter Topology

namespace RokickiConstant.MarkedMoments

theorem primeMeanError_mono {r R B Y Z : ℕ} {V : ℝ} (h : primeMeanError R B Y Z V)
    (hr : r ≤ R) : primeMeanError r B Y Z V := by
  obtain ⟨E,he,ha,ht⟩ := h
  have hs : testModuli r B ⊆ testModuli R B :=
    filter_subset_filter _ (Icc_subset_Icc_right hr)
  exact ⟨E,he,fun d hd ↦ ha d (hs hd),
    (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ ↦ he _)).trans ht⟩

theorem testScale_le (Y Z : ℕ) : testScale Y Z ≤ 1 := by
  unfold testScale
  by_cases h : Z-Y = 0
  · simp [h]
  rw [div_le_iff₀ (by positivity), one_mul]
  have hs := card_le_card (filter_subset Nat.Prime (Ico Y Z))
  rw [Nat.card_Ico] at hs
  exact_mod_cast hs

theorem primeErrorCost_bounds (n H r R Y Z : ℕ) {V : ℝ} (hV : 0 ≤ V)
    (hR : 0 < R) (hr : r ≤ R) :
    0 ≤ (1 + 2 * (H : ℝ)) * primeErrorCost n H r Y Z V ∧
    (1 + 2 * (H : ℝ)) * primeErrorCost n H r Y Z V ≤ logErrorCost n H R V := by
  have hc : 0 ≤ testScale Y Z := by unfold testScale; positivity
  have hc' := testScale_le Y Z
  have hg : 0 ≤ ramanujanMain r 1 0 := by
    rw [ramanujanMain_zero]
    exact sum_nonneg fun _ _ ↦ diagonalMass_nonneg _
  have hl : 0 ≤ Real.log R := Real.log_nonneg (by exact_mod_cast hR)
  have hg' : ramanujanMain r 1 0 ≤ Real.exp 2 * (1 + Real.log R) := by
    refine (foldedMassLaw_proof.2.1 _ _).trans (mul_le_mul_of_nonneg_left
      ((harmonic_le_one_add_log r).trans ?_) (Real.exp_pos _).le)
    by_cases hz : r = 0
    · simpa [hz] using hl
    · gcongr
  unfold primeErrorCost logErrorCost
  dsimp only
  refine ⟨by positivity, ?_⟩
  have hm : testScale Y Z * (V + r * (1 + 2 * (H : ℝ))) ≤
      V + R * (1 + 2 * (H : ℝ)) := by
    refine (mul_le_of_le_one_left (by positivity) hc').trans ?_
    gcongr
  have hs : testScale Y Z ^ 2 * (1 + (H : ℝ)) ≤ 1 + H :=
    mul_le_of_le_one_left (by positivity) (pow_le_one₀ hc hc')
  gcongr

end RokickiConstant.MarkedMoments
