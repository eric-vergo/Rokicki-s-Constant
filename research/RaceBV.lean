/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.RaceBVTargets
import research.RacePrimeCount
import research.RaceLattice
import research.MeanProgression

/-! # Prime shell lower bound from ordinary discrepancies in reduced classes -/

open Finset Filter Topology

namespace RokickiConstant.MarkedMoments

private theorem moduli_card (R B : ℕ) : ((testModuli R B).card : ℝ) ≤ R := by
  have h := card_le_card (filter_subset (fun r ↦ r.Coprime B) (Icc 1 R))
  rw [Nat.card_Icc] at h
  exact_mod_cast (h.trans (by omega : R + 1 - 1 ≤ R))

private theorem scale_eq (n Y Z : ℕ) :
    mainScale n Y Z = (testScale Y Z)^2 * (Z - Y : ℕ) / n := by
  unfold mainScale testScale
  by_cases h : Z-Y = 0
  · simp [h]
  field_simp

private theorem mixed_sum_le (n H R B Y Z h : ℕ) (V : ℝ)
    (hy : oddPrime n ≤ Y) (hyz : Y ≤ Z) (hz : Z ≤ oddPrime (2*n)) (hh : h ≤ H)
    (hH : H ≤ Y) (hv : primeMeanError R B Y Z V) :
    ∑ d ∈ testModuli R B, mixedError n Y Z (testScale Y Z) (mainScale n Y Z) h d ≤
      testScale Y Z * (V + R * (1 + 2 * (H : ℝ))) / n := by
  obtain ⟨E, he, ha, hs⟩ := hv
  have hc : 0 ≤ testScale Y Z := by unfold testScale; positivity
  refine (sum_le_sum fun d hd ↦ mixedErrorLaw_proof n Y Z d h _ _
    (mem_Icc.mp (mem_filter.mp hd).1).1 hy hyz hz (hh.trans hH) hc (he d) (ha d hd)).trans ?_
  rw [← sum_div, ← mul_sum]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply mul_le_mul_of_nonneg_left _ hc
  simp_rw [add_assoc]
  rw [sum_add_distrib, sum_const, nsmul_eq_mul]
  exact add_le_add hs (mul_le_mul (moduli_card _ _) (by gcongr) (by positivity) (by positivity))

private theorem square_sum_le (n H R B Y Z h : ℕ)
    (hyz : Y+H ≤ Z) (hz : Z ≤ oddPrime (2*n)) (hh : h ≤ H) :
    ∑ d ∈ testModuli R B, ∑ e ∈ testModuli R B,
        squareError n Y Z (testScale Y Z) (mainScale n Y Z) h d e ≤
      (R : ℝ)^2 * ((testScale Y Z)^2 * (1 + H) / n) := by
  rw [scale_eq]
  refine (sum_le_sum fun d hd ↦ sum_le_sum fun e he ↦
    squareErrorLaw_proof n Y Z d e h _ (mem_Icc.mp (mem_filter.mp hd).1).1
      (mem_Icc.mp (mem_filter.mp he).1).1 (by omega) hz).trans ?_
  rw [sq (R : ℝ), mul_assoc]
  simp only [sum_const, nsmul_eq_mul]
  have hc := moduli_card R B
  gcongr <;> exact Nat.cast_le.mp hc

theorem raceBVLaw_proof : raceBVLaw := by
  intro H R B Y Z V θ h
  obtain ⟨hp, hd, hf, ht⟩ := h
  apply meanProgressionLaw_proof H R B Y Z (fun n ↦ testScale (Y n) (Z n))
    (fun n ↦ mainScale n (Y n) (Z n)) θ (hp.mono fun _ hn ↦ hn.1)
  refine ⟨hd, hf, _, ht, ?_⟩
  filter_upwards [hp] with n hn h hh
  obtain ⟨_, hH, hy, hyz, hz, hv⟩ := hn
  have hV : 0 ≤ V n := by
    obtain ⟨E, he, _, hs⟩ := hv
    exact (sum_nonneg fun d _ ↦ he d).trans hs
  unfold primeErrorCost
  dsimp only
  have hc : 0 ≤ testScale (Y n) (Z n) := by unfold testScale; positivity
  constructor
  · apply le_add_of_le_of_nonneg _ (by positivity)
    exact mul_le_mul_of_nonneg_left
      (mixed_sum_le _ _ _ _ _ _ _ _ hy (by omega) hz hh hH hv) (sq_nonneg _)
  · apply le_add_of_nonneg_of_le (by positivity)
    exact mul_le_mul_of_nonneg_left (square_sum_le _ _ _ _ _ _ _ hyz hz hh) (by positivity)

end RokickiConstant.MarkedMoments

#print axioms RokickiConstant.MarkedMoments.raceBVLaw_proof
