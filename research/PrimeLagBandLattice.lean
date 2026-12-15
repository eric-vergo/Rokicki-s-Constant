/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagBandShiftTargets
import research.PrimeLagBandCovariance
import research.RaceLattice

/-! # The bounded physical interval gives the capped squared correlation -/

open Finset Filter Real ArithmeticFunction
open scoped ArithmeticFunction.Moebius
namespace RokickiConstant.MarkedMoments.Lag.Band

variable {y : ℕ}

private theorem expand_product (hy : 2 ≤ y) (Y Z h : ℕ) :
    ∑ i ∈ Ico Y (Z-h), test y 20 i * test y 20 (i+h) =
      ∑ d ∈ moduli y, divWeight y d * ∑ e ∈ moduli y, divWeight y e *
        (#{i ∈ Ico Y (Z-h) | d ∣ i ∧ e ∣ i+h} : ℝ) := by
  have he (i) : test y 20 i * test y 20 (i+h) =
      ∑ d ∈ moduli y, divWeight y d * ∑ e ∈ moduli y, divWeight y e *
        (if d ∣ i ∧ e ∣ i+h then 1 else 0) := by
    rw [(divisorExpansion_proof y hy).1,(divisorExpansion_proof y hy).1,sum_mul_sum]
    refine sum_congr rfl fun d _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun e _ ↦ ?_
    split_ifs <;> simp_all only [mul_zero,zero_mul,mul_one] <;> tauto
  simp_rw [he]
  rw [sum_comm]
  refine sum_congr rfl fun d _ ↦ ?_
  rw [← mul_sum,sum_comm]
  simp only [← mul_sum,← sum_filter,sum_const,nsmul_eq_mul,mul_one]

private theorem size_bound (y : ℕ) : ((moduli y).card:ℝ) ≤ (y:ℝ)^42 := by
  have hs : moduli y ⊆ Ioc 0 (y^42) :=
    fun _ hd ↦ mem_Ioc.mpr ⟨(member_mod hd).1,(member_mod hd).2.1⟩
  have h := card_le_card hs
  rw [Nat.card_Ioc,Nat.sub_zero] at h
  exact_mod_cast h

theorem latticeBound_proof : latticeBound := by
  intro y Y Z h hy hz
  have hb := (divisorExpansion_proof y hy).2
  let S := moduli y
  let E := euler (allPrimes y)
  let f (d e : ℕ) := (#{i ∈ Ico Y (Z-h) | d ∣ i ∧ e ∣ i+h} : ℝ) -
    (Z-Y:ℕ) * crtDensity d e h
  have hm (d) (hd : d ∈ S) (e) (he : e ∈ S) :
      |divWeight y d * (divWeight y e * f d e)| ≤ E^2 * (1+(h:ℝ)) := by
    rw [← mul_assoc,abs_mul,abs_mul,sq]
    exact mul_le_mul (mul_le_mul (hb _ hd) (hb _ he) (abs_nonneg _) (euler_pos all_prime).le)
      (raceLatticeLaw_proof _ _ _ _ _ (member_mod hd).1 (member_mod he).1 hz)
      (abs_nonneg _) (mul_self_nonneg _)
  rw [expand_product hy,← ((covarianceLaw_proof y hy).2 h).2]
  have he : (∑ d ∈ S, divWeight y d * ∑ e ∈ S, divWeight y e * f d e) =
      (∑ d ∈ S, divWeight y d * ∑ e ∈ S, divWeight y e *
        (#{i ∈ Ico Y (Z-h) | d ∣ i ∧ e ∣ i+h} : ℝ)) -
      (Z-Y:ℕ) * ∑ d ∈ S, divWeight y d * ∑ e ∈ S, divWeight y e * crtDensity d e h := by
    simp only [f,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
  rw [← he]
  simp only [mul_sum]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun d hd ↦
    (abs_sum_le_sum_abs ..).trans (sum_le_sum (hm d hd))).trans ?_)
  rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,← mul_assoc,← sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (size_bound y) _) (sq_nonneg _)) (by positivity)

end RokickiConstant.MarkedMoments.Lag.Band
#print axioms RokickiConstant.MarkedMoments.Lag.Band.latticeBound_proof
