/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import Mathlib.NumberTheory.SelbergSieve

/-! # A finite Selberg upper bound for translates of a prime tuple -/

open Finset
namespace RokickiConstant.PrimeTupleSelberg

/-- Product tested by the sieve at a starting integer. -/
def shiftProduct (T : Finset ℕ) (n : ℕ) := ∏ a ∈ T, (n + a)

/-- Finite sifted tuple count, with arbitrary normalized Selberg weights. -/
def finiteWeightedBound : Prop := ∀ (T : Finset ℕ) (P X : ℕ) (w : ℕ → ℝ), w 1 = 1 →
    (((range X).filter fun n ↦ P.Coprime (shiftProduct T n)).card : ℝ) ≤
      ∑ n ∈ range X, ∑ d ∈ (P.gcd (shiftProduct T n)).divisors, BoundingSieve.lambdaSquared w d

/-- Apply the upper Möbius inequality pointwise to the gcd of the translate
product and the sieve modulus; repeated product values keep their multiplicity. -/
theorem finiteWeightedBound_proof : finiteWeightedBound := by
  intro T P X w hw
  classical
  calc
    _ = ∑ n ∈ range X, (if P.Coprime (shiftProduct T n) then (1 : ℝ) else 0) := by
      simp
    _ ≤ _ := by
      apply sum_le_sum
      intro n hn
      exact BoundingSieve.upperMoebius_lambdaSquared w hw (P.gcd (shiftProduct T n))

/-- The local input is the actual number of translates divisible by each
squarefree sieve divisor. The upper bound itself allows every nonzero modulus. -/
theorem sifted_card_le_weighted_local_counts (T : Finset ℕ) {P : ℕ} (hP : P ≠ 0)
    (X : ℕ) (w : ℕ → ℝ) (hw : w 1 = 1) :
    (((range X).filter fun n ↦ P.Coprime (shiftProduct T n)).card : ℝ) ≤
      ∑ d ∈ P.divisors, BoundingSieve.lambdaSquared w d *
        (((range X).filter fun n ↦ d ∣ shiftProduct T n).card : ℝ) := by
  apply (finiteWeightedBound_proof T P X w hw).trans_eq
  calc
    _ = ∑ n ∈ range X, ∑ d ∈ P.divisors,
        if d ∣ shiftProduct T n then BoundingSieve.lambdaSquared w d else 0 := by
      apply sum_congr rfl
      intro n hn
      rw [← sum_filter]
      congr 1
      ext d
      simp [Nat.mem_divisors, Nat.dvd_gcd_iff, hP]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro d hd
      rw [← sum_filter]
      simp [nsmul_eq_mul, mul_comm]

end RokickiConstant.PrimeTupleSelberg

#print axioms RokickiConstant.PrimeTupleSelberg.finiteWeightedBound_proof

#print axioms RokickiConstant.PrimeTupleSelberg.sifted_card_le_weighted_local_counts
