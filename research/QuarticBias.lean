/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.QuarticQuadratic
import RokickiConstant.General.GeneratingSeries

/-! # Bias of the least nonsquare conditional on distinct first failures -/

open Filter
open scoped Topology
namespace RokickiConstant.QuarticNonresidue

/-- The least nonsquare is three modulo four, and its rank differs from the quartic failure. -/
def strictClassThree (P : ℕ) : Prop :=
  (∃ t, oddPrime t % 4 = 3 ∧ quadraticAt t P) ∧ distinctFailures P

private theorem binary_class_sum :
    (∑' t, if oddPrime t % 4 = 3 then (1/2 : ℝ)^t*(1/2) else 0) =
      Real.rokickiConstant := by
  unfold Real.rokickiConstant
  apply tsum_congr
  intro t
  by_cases h : Nat.nth Nat.Prime (t+1) % 4 = 3 <;>
    simp [Real.rokickiDigit, oddPrime, h, div_eq_mul_inv, pow_succ, mul_comm]

private theorem quartic_class_sum :
    (∑' t, if oddPrime t % 4 = 3 then (1/4 : ℝ)^t*(1/2) else 0) =
      2 * Real.rokickiConstantBase 4 := by
  unfold Real.rokickiConstantBase
  rw [← tsum_mul_left]
  apply tsum_congr
  intro t
  by_cases h : Nat.nth Nat.Prime (t+1) % 4 = 3 <;>
    simp [Real.rokickiDigit, oddPrime, h, div_eq_mul_inv, pow_succ] <;> ring

/-- On the quartic-eligible population, the absolute class-three density is ρ. -/
theorem quadratic_class_three_density (h : FiniteSplittingLaw) :
    HasDensity (fun P ↦ ∃ t, oddPrime t % 4 = 3 ∧ quadraticAt t P) Real.rokickiConstant := by
  rw [← binary_class_sum]
  exact quadratic_density h _

/-- Among eligible moduli with distinct failures, the first nonsquare is three modulo four
with conditional probability three times the difference of the binary and quartic readings. -/
theorem strict_class_three_limit (h : FiniteSplittingLaw) :
    Tendsto (fun X ↦ (count strictClassThree X : ℝ) / count distinctFailures X) atTop
      (𝓝 (3 * (Real.rokickiConstant - 2 * Real.rokickiConstantBase 4))) := by
  have H := distinct_conditional_density h (fun t ↦ oddPrime t % 4 = 3)
  rw [binary_class_sum, quartic_class_sum] at H
  convert H using 1
  funext X
  congr 3
  ext P
  exact (strict_class_iff _ _).symm

end RokickiConstant.QuarticNonresidue
