/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PrimeKernel
import research.PrimeKernelLowerTargets

/-! # The diagonal dominates the centered prime kernel up to a uniform remainder -/

open Finset Real
namespace RokickiConstant.MarkedMoments

theorem centeredCount_nonneg (X Z : ℕ) {m : ℝ} (hm : |m| ≤ 1) :
    0 ≤ centeredCount X Z m := by
  apply sum_nonneg
  intro p _
  obtain ⟨hl,hu⟩ := abs_le.mp hm
  rw [ZMod.χ₄_nat_eq_if_mod_four]
  split_ifs <;> push_cast <;> linarith

theorem primeKernelLower_of_remainder (h : primeRemainderLaw) : primeKernelLowerLaw := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,?_⟩
  intro X Z H m hx hz hz' hh hlow hhigh hm
  have he : ∑ ℓ ∈ testPrimes H, primeKernel X Z H ℓ m =
      centeredCount X Z m * ∑ ℓ ∈ testPrimes H, primeMain H ℓ -
        (∑ ℓ ∈ testPrimes H, modulusRemainder X Z H ℓ m).re := by
    rw [Complex.re_sum, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro ℓ hl
    obtain ⟨hi,hp⟩ := mem_filter.mp hl
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hi
    have hk := (primeKernelLaw_proof X Z H ℓ m hp hh h₁.le (h₂.trans_lt hlow)).2
    simpa only [Complex.ofReal_re, Complex.sub_re, ← Complex.ofReal_mul] using
      congrArg Complex.re hk
  rw [he]
  refine sub_le_sub (mul_le_mul_of_nonneg_left ?_ (centeredCount_nonneg X Z hm))
    ((Complex.re_le_norm _).trans (h X Z H m hx hz hz' hh hhigh hm))
  rw [mul_sum]
  apply sum_le_sum
  intro ℓ hl
  obtain ⟨hi,hp⟩ := mem_filter.mp hl
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hi
  rw [← mul_div_assoc, mul_one]
  exact primeMain_leading hh h₁.le

end RokickiConstant.MarkedMoments

#print axioms RokickiConstant.MarkedMoments.primeKernelLower_of_remainder
