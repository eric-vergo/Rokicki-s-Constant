/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Log.Sum
import Mathlib.Tactic

/-! # Uniform bounds for the logarithmically weighted reciprocal Mangoldt sum -/

open Finset Real ArithmeticFunction
open scoped ArithmeticFunction
namespace RokickiConstant.LeastNonresidueSieve

/-- Sum of the von Mangoldt weight divided by its argument through N. -/
noncomputable def weightedMass (N : ℕ) : ℝ := ∑ d ∈ range (N+1), vonMangoldt d / d

private theorem log_factorial_eq (N : ℕ) :
    Real.log N.factorial = ∑ d ∈ range (N+1), (N / d : ℕ) * vonMangoldt d := by
  rw [← sum_log_add_one_eq_log_factorial]
  have hd (i : ℕ) (hi : i ∈ range N) :
      Real.log (i+1 : ℕ) = ∑ d ∈ range (N+1), (if d ∣ i+1 then vonMangoldt d else 0) := by
    rw [← vonMangoldt_sum, ← sum_filter]
    congr 1
    ext d
    simp only [Nat.mem_divisors,
      mem_filter, mem_range]
    exact ⟨fun h ↦ ⟨by have := Nat.le_of_dvd (Nat.succ_pos _) h.1; have := mem_range.mp hi; omega,h.1⟩,
      fun h ↦ ⟨h.2, by omega⟩⟩
  simp only [← Nat.cast_add_one]
  rw [sum_congr rfl hd,sum_comm]
  apply sum_congr rfl
  intro d hd
  simp only [← sum_filter, sum_const, nsmul_eq_mul, Nat.card_multiples]

/-- The first Mertens estimate with a uniform additive error, proved via log(N!). -/
theorem weightedMass_bounds {N : ℕ} (hN : 0 < N) :
    Real.log N - 1 ≤ weightedMass N ∧ weightedMass N ≤ Real.log N + 2*(Real.log 4+4) := by
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have htop (d : ℕ) : ((N / d : ℕ) : ℝ) ≤ (N:ℝ)/d := Nat.cast_div_le
  have hbot (d : ℕ) : (N : ℝ)/d ≤ ((N/d : ℕ) : ℝ) + 1 := by
    by_cases hd : d = 0
    · simp [hd]
    · apply (div_le_iff₀ (by positivity : 0 < (d:ℝ))).2
      rw [mul_comm]
      exact_mod_cast (Nat.lt_mul_div_succ N (Nat.pos_of_ne_zero hd)).le
  have hm : (N:ℝ) * weightedMass N = ∑ d ∈ range (N+1), ((N:ℝ)/d)*vonMangoldt d := by
    simp [weightedMass, mul_sum, div_eq_mul_inv, mul_comm, mul_assoc]
  have h₁ : Real.log N.factorial ≤ (N:ℝ)*weightedMass N := by
    rw [hm,log_factorial_eq]
    exact sum_le_sum fun d _ ↦ mul_le_mul_of_nonneg_right (htop d) vonMangoldt_nonneg
  have h₂ : (N:ℝ)*weightedMass N ≤ Real.log N.factorial + ∑ d ∈ range (N+1), vonMangoldt d := by
    rw [hm,log_factorial_eq,←sum_add_distrib]
    exact sum_le_sum fun d _ ↦ by
      simpa [add_mul] using mul_le_mul_of_nonneg_right (hbot d) (@vonMangoldt_nonneg d)
  have hlo := le_sum_log_nat (N := N)
  rw [sum_log_eq_log_factorial] at hlo
  have hup := sum_log_le' (x := (N:ℝ)) (by exact_mod_cast hN)
  rw [Nat.floor_natCast,sum_log_eq_log_factorial] at hup
  have hv := Chebyshev.sum_range_vonMangoldt_le (N+1)
  push_cast at hv
  constructor
  · apply (le_of_mul_le_mul_left _ hN')
    nlinarith
  · have h1 : 1 ≤ (N:ℝ) := by exact_mod_cast hN
    have := mul_nonneg (sub_nonneg.mpr h1) (by positivity : (0:ℝ) ≤ Real.log 4 + 4)
    apply (le_of_mul_le_mul_left _ hN')
    nlinarith

end RokickiConstant.LeastNonresidueSieve
#print axioms RokickiConstant.LeastNonresidueSieve.weightedMass_bounds
