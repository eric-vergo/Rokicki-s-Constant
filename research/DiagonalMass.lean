/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.FoldedMassTargets
import Mathlib.Data.Nat.Prime.Factorial

/-! # A uniform second-moment bound on the diagonal summands -/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace RokickiConstant.MarkedMoments

theorem diagonalMass_nonneg (d : ℕ) : 0 ≤ diagonalMass d := by
  simp only [diagonalMass, coe_mk]
  positivity

theorem diagonalMass_mult : diagonalMass.IsMultiplicative := by
  refine ⟨by simp [diagonalMass], ?_⟩
  intro a b h
  simp only [diagonalMass, coe_mk, isMultiplicative_moebius.2 h, Nat.totient_mul h,
    Int.cast_mul, Nat.cast_mul, mul_pow, div_mul_div_comm]

theorem diagonalMass_squarefree {d : ℕ} (hd : Squarefree d) :
    diagonalMass d = 1 / (d.totient : ℝ) := by
  simp only [diagonalMass, coe_mk, ← Int.cast_pow, moebius_sq_eq_one_of_squarefree hd,
    Int.cast_one]

theorem diagonalMass_zero {d : ℕ} (hd : ¬Squarefree d) : diagonalMass d = 0 := by
  simp [diagonalMass, moebius_eq_zero_of_not_squarefree hd]

private noncomputable def massSq : ArithmeticFunction ℝ :=
  ⟨fun d ↦ (diagonalMass d)^2, by simp⟩

private theorem massSq_mult : massSq.IsMultiplicative := by
  refine ⟨by simp [massSq, diagonalMass], ?_⟩
  intro a b h
  simp only [massSq, coe_mk, diagonalMass_mult.2 h, mul_pow]

private theorem prime_mass (p : ℕ) (hp : p.Prime) :
    (diagonalMass p)^2 ≤ 2 / ((p : ℝ)-1) - 2 / p := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h₁ : (0 : ℝ) < p := by linarith
  have h₂ : (0 : ℝ) < (p : ℝ)-1 := by linarith
  rw [diagonalMass_squarefree hp.squarefree, Nat.totient_prime hp, Nat.cast_sub hp.one_le,
    Nat.cast_one]
  field_simp
  linarith

private theorem prime_mass_sum (R : ℕ) :
    ∑ p ∈ R.factorial.primeFactors, (diagonalMass p)^2 ≤ 2 := by
  let f := fun n : ℕ ↦ 2 / ((n : ℝ)+1)
  have hs : R.factorial.primeFactors ⊆ Ico 2 (R+1) := by
    intro p hp
    obtain ⟨h, hd, _⟩ := Nat.mem_primeFactors.mp hp
    exact mem_Ico.mpr ⟨h.two_le, Nat.lt_succ_of_le (h.dvd_factorial.mp hd)⟩
  have hm : ∑ p ∈ R.factorial.primeFactors, (diagonalMass p)^2 ≤
      ∑ p ∈ Ico 2 (R+1), (2 / ((p : ℝ)-1) - 2 / p) := by
    refine (sum_le_sum fun p hp ↦ prime_mass p (Nat.prime_of_mem_primeFactors hp)).trans ?_
    apply sum_le_sum_of_subset_of_nonneg hs
    intro p hp _
    have hp' : (2 : ℝ) ≤ p := by exact_mod_cast (mem_Ico.mp hp).1
    exact sub_nonneg.mpr (div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith))
  refine hm.trans ?_
  rw [sum_Ico_eq_sum_range]
  calc
    _ ≤ ∑ k ∈ range (R + 1 - 2), (f k - f (k+1)) := by
      apply sum_le_sum
      intro k _
      unfold f
      push_cast
      apply le_of_eq
      ring
    _ ≤ 2 := by
      rw [sum_range_sub']
      have hf : 0 ≤ f (R + 1 - 2) := by unfold f; positivity
      exact (sub_le_self _ hf).trans (by norm_num [f])

theorem diagonalMass_sq_sum (R : ℕ) :
    ∑ d ∈ Icc 1 R, (diagonalMass d)^2 ≤ Real.exp 2 := by
  let Q := ∏ p ∈ R.factorial.primeFactors, p
  have hQ : Squarefree Q := Nat.squarefree_prod_primeFactors _
  have hsum : ∑ d ∈ Icc 1 R, (diagonalMass d)^2 ≤ ∑ d ∈ Q.divisors, massSq d := by
    let S := (Icc 1 R).filter fun d ↦ Squarefree d
    have he : ∑ d ∈ Icc 1 R, (diagonalMass d)^2 = ∑ d ∈ S, massSq d := by
      symm
      apply sum_subset (filter_subset _ _)
      intro d hd hn
      have hf : ¬Squarefree d := fun h ↦ hn (mem_filter.mpr ⟨hd,h⟩)
      simp [massSq, diagonalMass_zero hf]
    rw [he]
    apply sum_le_sum_of_subset_of_nonneg _ (fun d _ _ ↦ sq_nonneg _)
    intro d hd
    obtain ⟨hd',hs⟩ := mem_filter.mp hd
    obtain ⟨hd₁,hd₂⟩ := mem_Icc.mp hd'
    rw [Nat.mem_divisors]
    refine ⟨?_, hQ.ne_zero⟩
    rw [← Nat.prod_primeFactors_of_squarefree hs]
    exact Finset.prod_dvd_prod_of_subset _ _ _
      (Nat.primeFactors_mono (Nat.dvd_factorial hd₁ hd₂) (Nat.factorial_ne_zero R))
  refine hsum.trans ?_
  rw [← massSq_mult.prodPrimeFactors_one_add_of_squarefree hQ,
    show Q.primeFactors = R.factorial.primeFactors from Nat.primeFactors_prod_primeFactors _]
  refine le_trans ?_ (Real.exp_le_exp.mpr (prime_mass_sum R))
  rw [Real.exp_sum]
  apply Finset.prod_le_prod₀
  · exact fun p _ ↦ add_nonneg zero_le_one (sq_nonneg _)
  · exact fun p _ ↦ by rw [add_comm]; exact Real.add_one_le_exp _

end RokickiConstant.MarkedMoments
