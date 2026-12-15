/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagProjection
import research.RaceLog

/-! # Keep both correlations before applying the energy inequality -/

open Finset Filter Topology
namespace RokickiConstant.MarkedMoments.Lag

private theorem moduli_one (R : ℕ) : ((testModuli R 1).card : ℝ) = R := by
  simp [testModuli,Nat.card_Icc]

private theorem both_budgets (n H R Y Z h : ℕ) (V : ℝ) (hh : h ≤ H) (hH : H ≤ Y)
    (hy : oddPrime n ≤ Y) (hyz : Y+H ≤ Z) (hz : Z ≤ oddPrime (2*n))
    (hv : primeMeanError R 1 Y Z V) :
    let c := testScale Y Z
    let w := mainScale n Y Z
    divisorBudget R 1 (mixedError n Y Z c w h) ≤ primeErrorCost n H R Y Z V ∧
      divisorBudget R 1 (fun d ↦ divisorBudget R 1 (squareError n Y Z c w h d)) ≤
        primeErrorCost n H R Y Z V := by
  obtain ⟨E,hE,he,hs⟩ := hv
  have hV : 0 ≤ V := (sum_nonneg fun d _ ↦ hE d).trans hs
  have hc : 0 ≤ testScale Y Z := by unfold testScale; positivity
  have hp (d : ℕ) (hd : d ∈ testModuli R 1) : 0 < d := (mem_Icc.mp (mem_filter.mp hd).1).1
  dsimp only [primeErrorCost]
  constructor
  · refine le_add_of_le_of_nonneg ((divisorBudgetLaw_proof _ _ _ (fun _ ↦ abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))) (by positivity)
    refine (sum_le_sum fun d hd ↦ mixedErrorLaw_proof n Y Z d h _ _ (hp d hd) hy (by omega)
      hz (hh.trans hH) hc (hE d) (he d hd)).trans ?_
    rw [← sum_div,← mul_sum]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hc) (Nat.cast_nonneg _)
    simp_rw [add_assoc]
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,moduli_one]
    exact add_le_add hs (by gcongr)
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    have hw : mainScale n Y Z = (testScale Y Z)^2 * (Z - Y : ℕ) / n := by
      unfold mainScale testScale
      by_cases he : Z-Y = 0
      · simp [he]
      field_simp
    rw [hw]
    have hn (d : ℕ) : 0 ≤ divisorBudget R 1
        (squareError n Y Z (testScale Y Z) ((testScale Y Z)^2 * (Z-Y:ℕ) / n) h d) :=
      sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _)
        (sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))
    refine (divisorBudgetLaw_proof _ _ _ hn).trans ?_
    rw [show 4 = 2 + 2 from rfl,pow_add,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    refine (sum_le_sum fun d _ ↦ divisorBudgetLaw_proof R 1 _ (fun _ ↦ abs_nonneg _)).trans ?_
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    refine (sum_le_sum fun d hd ↦ sum_le_sum fun e he ↦
      squareErrorLaw_proof n Y Z d e h _ (hp d hd) (hp e he) (by omega) hz).trans ?_
    simp only [sum_const,nsmul_eq_mul,moduli_one,sq (R:ℝ),mul_assoc]
    gcongr

theorem shift_of_bv (H R Y Z : ℕ → ℕ) (V : ℕ → ℝ) (θ : ℝ)
    (hi : raceBVInput H R (fun _ ↦ 1) Y Z V θ) :
    shellShiftInput H R (fun _ ↦ 1) Y Z
      (fun n ↦ testScale (Y n) (Z n)) (fun n ↦ mainScale n (Y n) (Z n)) θ := by
  obtain ⟨hp,hd,hf,ht⟩ := hi
  constructor
  · refine ⟨hd,hf,_,ht,?_⟩
    filter_upwards [hp] with n hn h hh
    obtain ⟨_,hH,hy,hyz,hz,hv⟩ := hn
    exact (mixedError_le ..).trans (both_budgets _ _ _ _ _ _ _ hh hH hy hyz hz hv).1
  · refine ⟨hd,hf,_,ht,?_⟩
    filter_upwards [hp] with n hn h hh
    obtain ⟨_,hH,hy,hyz,hz,hv⟩ := hn
    exact (squareError_le ..).trans (both_budgets _ _ _ _ _ _ _ hh hH hy hyz hz hv).2

end RokickiConstant.MarkedMoments.Lag
#print axioms RokickiConstant.MarkedMoments.Lag.shift_of_bv
