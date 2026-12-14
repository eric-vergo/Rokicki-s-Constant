/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.RaceLogCost

/-! # Extracting height and discrepancy bounds from a small projection cost -/

open Finset Filter Topology Real
namespace RokickiConstant.MarkedMoments

theorem logCost_controls {n H R : ℕ} {V : ℝ} (hn : 0 < n) (hr : 0 < R) (hv : 0 ≤ V)
    (hc : logErrorCost n H R V ≤ 1) : (H : ℝ) * V ≤ n ∧ H ≤ n ∧ R ≤ n := by
  let L := exp 2 * (1 + log R)
  have hl : 1 ≤ L := one_le_mul_of_one_le_of_one_le
    (Real.one_le_exp (by norm_num)) (le_add_of_nonneg_right (log_nonneg (by exact_mod_cast hr)))
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hr' : (1 : ℝ) ≤ R := by exact_mod_cast hr
  have hm : (V + R * (1 + 2 * (H : ℝ))) / n ≤ L^2 *
      ((V + R * (1 + 2 * (H : ℝ))) / n) + L^4 * ((R : ℝ)^2 * ((1 + (H : ℝ)) / n)) := by
    exact le_add_of_le_of_nonneg (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hl))
      (by positivity)
  have h₁ := (mul_le_mul_of_nonneg_left hm
    (show 0 ≤ 1 + 2 * (H : ℝ) by positivity)).trans hc
  rw [← mul_div_assoc, div_le_iff₀ hn', one_mul] at h₁
  have h₂ : V + R * (1 + 2 * (H : ℝ)) ≤ n :=
    (le_mul_of_one_le_left (by positivity) (by simp)).trans h₁
  have h₃ : 1 + 2 * (H : ℝ) ≤ n := (le_mul_of_one_le_left (by positivity) hr').trans
    ((le_add_of_nonneg_left hv).trans h₂)
  refine ⟨?_, ?_, ?_⟩
  · refine le_trans ?_ h₁
    apply mul_le_mul _ _ hv (by positivity)
    · linarith [Nat.cast_nonneg (α := ℝ) H]
    · exact le_add_of_nonneg_right (by positivity)
  · exact_mod_cast (show (H : ℝ) ≤ n by linarith [Nat.cast_nonneg (α := ℝ) H])
  · have h₄ : (R : ℝ) ≤ n := (le_mul_of_one_le_right (by positivity)
      (by simp)).trans ((le_add_of_nonneg_left hv).trans h₂)
    exact_mod_cast h₄

theorem eventually_four {H R B Y Z : ℕ → ℕ} {V : ℕ → ℝ} {θ : ℝ}
    (h : raceLogInput H R B Y Z V θ) (hθ : 0 < θ) :
    ∀ᶠ n in atTop, 4 ∈ testModuli (R n) (B n) := by
  obtain ⟨hp,hb,hd,hw,_⟩ := h
  have hl := hw.mul_const (log 4)
  rw [zero_mul] at hl
  filter_upwards [hp, hb.eventually (gt_mem_nhds zero_lt_one),
    hl.eventually (gt_mem_nhds (half_pos hθ)), hd.eventually (lt_mem_nhds (half_lt_self hθ))]
    with n hn hb' hw' hd'
  obtain ⟨hh,_,_,_,_,_,hr,hB⟩ := hn
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by decide, ?_⟩, ?_⟩
  · have hs : 0 ≤ mainScale n (Y n) (Z n) := by unfold mainScale testScale; positivity
    have hg : 0 ≤ log ((4 * H n : ℕ) : ℝ) :=
      log_nonneg (by exact_mod_cast (show 1 ≤ 4 * H n by omega))
    by_contra! hlt
    apply hd'.not_ge
    refine le_trans ?_ hw'.le
    exact mul_le_mul (le_mul_of_one_le_right hs (by linarith))
      (log_le_log (by positivity) (by exact_mod_cast hlt.le))
      (log_nonneg (by exact_mod_cast hr)) (by positivity)
  · rcases hB with hB | hB
    · simp [hB]
    · have hne : B n ≠ 2 := by intro he; norm_num [he] at hb'
      have ho := hB.odd_of_ne_two hne
      exact ho.coprime_two_left.mul_left ho.coprime_two_left

end RokickiConstant.MarkedMoments
