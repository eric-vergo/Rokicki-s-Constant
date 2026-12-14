/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.ShellProgressionTargets
import research.ShellShift
import research.RaceCorrelation

/-! # Passing from residue-class and intersection counts to the shell bound -/

open Finset Filter Topology ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace RokickiConstant.MarkedMoments

private noncomputable def shiftMap (n h : ℕ) (P : ℕ → ℝ) : (ℕ → ℝ) →ₗ[ℝ] ℝ where
  toFun F := shellShift n P F h
  map_add' A B := by
    unfold shellShift symShift
    rw [← add_div, ← add_div, ← sum_add_distrib]
    congr 2
    apply sum_congr rfl
    intro i _
    simp only [Pi.add_apply]
    split <;> ring
  map_smul' a F := by
    simp only [RingHom.id_apply, smul_eq_mul, shellShift, symShift, ← mul_div_assoc, mul_sum]
    congr 2
    apply sum_congr rfl
    intro i _
    simp only [Pi.smul_apply, smul_eq_mul]
    split <;> ring

private theorem shellShift_comm (n h : ℕ) (A B : ℕ → ℝ) :
    shellShift n A B h = shellShift n B A h := by
  unfold shellShift symShift
  congr 2
  apply sum_congr rfl
  intro i _
  split <;> ring

private theorem divisorTest_sum (R B Y Z : ℕ) (c : ℝ) :
    divisorTest R B Y Z c =
      ∑ r ∈ testModuli R B, ((μ r : ℝ) / r.totient) •
        ∑ d ∈ r.divisors, ((d : ℝ) * μ (r/d)) • progressionTest Y Z c d := by
  funext i
  by_cases hi : i ∈ Ico Y Z
  · simp only [divisorTest, hi, ↓reduceIte, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      progressionTest, true_and, ramanujan, mul_sum]
    apply sum_congr rfl
    intro r _
    apply sum_congr rfl
    intro d _
    split <;> ring
  · simp [divisorTest, progressionTest, hi]

theorem shellShift_divisorTest (R B Y Z n h : ℕ) (c : ℝ) (P : ℕ → ℝ) :
    shellShift n P (divisorTest R B Y Z c) h =
      divisorAverage R B (fun d ↦ shellShift n P (progressionTest Y Z c d) h) := by
  change shiftMap n h P (divisorTest R B Y Z c) = _
  rw [divisorTest_sum]
  simp only [map_sum, map_smul, smul_eq_mul]
  rfl

theorem divisorAverage_error (R B : ℕ) (w : ℝ) (F G E : ℕ → ℝ)
    (he : ∀ d, |F d - w * G d| ≤ E d) :
    |divisorAverage R B F - w * divisorAverage R B G| ≤ divisorBudget R B E := by
  unfold divisorAverage divisorBudget
  rw [mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ ↦ ?_)
  rw [mul_left_comm w, ← mul_sub, abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d _ ↦ ?_)
  rw [mul_left_comm w, ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (he d) (abs_nonneg _)

theorem mixedError_le (R B Y Z n h : ℕ) (c w : ℝ) :
    |shellShift n (shellPrimes n) (divisorTest R B Y Z c) h - w * ramanujanMain R B h| ≤
      divisorBudget R B (mixedError n Y Z c w h) := by
  rw [shellShift_divisorTest, ← divisorAverage_reduced]
  exact divisorAverage_error _ _ _ _ _ _ fun _ ↦ le_rfl

theorem squareError_le (R B Y Z n h : ℕ) (c w : ℝ) :
    |shellShift n (divisorTest R B Y Z c) (divisorTest R B Y Z c) h -
        w * ramanujanMain R B h| ≤
      divisorBudget R B (fun d ↦ divisorBudget R B (squareError n Y Z c w h d)) := by
  rw [shellShift_divisorTest, ← divisorAverage_crt]
  apply divisorAverage_error
  intro d
  rw [shellShift_comm, shellShift_divisorTest]
  exact divisorAverage_error _ _ _ _ _ _ fun _ ↦ le_rfl

theorem shellProgressionLaw_proof : shellProgressionLaw := by
  intro H R B Y Z c w θ hH hp
  obtain ⟨hd, hb, δ, hδ, he⟩ := hp
  apply shellShiftLaw_proof.2 H R B Y Z c w θ hH
  constructor
  · refine ⟨hd, hb, δ, hδ, ?_⟩
    filter_upwards [he] with n hn h hh
    exact (mixedError_le _ _ _ _ _ _ _ _).trans (hn h hh).1
  · refine ⟨hd, hb, δ, hδ, ?_⟩
    filter_upwards [he] with n hn h hh
    exact (squareError_le _ _ _ _ _ _ _ _).trans (hn h hh).2

end RokickiConstant.MarkedMoments

#print axioms RokickiConstant.MarkedMoments.shellProgressionLaw_proof
