/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.LeastNonresidueWeightedLaw
import Mathlib.NumberTheory.DirichletCharacter.Bounds

/-! # Complex statistics and character-weighted first moments -/

open Finset Filter
open scoped Topology
namespace RokickiConstant.LeastNonresidueSieve
open LeastNonresidueMeanTargets

/-- The empirical complex mean over the odd prime moduli below X. -/
noncomputable def complexMean (g : ℕ → ℂ) (X : ℕ) : ℂ :=
  let P := (range X).filter fun p ↦ p.Prime ∧ 2<p
  (P.card : ℝ)⁻¹ • ∑ p ∈ P, g (leastNonresidue p)

/-- First-moment transfer for complex statistics dominated by the prime argument. -/
theorem tendsto_complexMean (g : ℕ → ℂ) (hg : ∀ p, p.Prime → ‖g p‖ ≤ p) :
    Tendsto (complexMean g) atTop (𝓝 (∑' t, ((2:ℝ)^(t+1))⁻¹ • g (Nat.nth Nat.Prime t))) := by
  have hr := tendsto_mean_statistic (fun p ↦ (g p).re) (fun p h ↦
    (Complex.abs_re_le_norm _).trans (hg p h))
  have hi := tendsto_mean_statistic (fun p ↦ (g p).im) (fun p h ↦
    (Complex.abs_im_le_norm _).trans (hg p h))
  have hs : Summable fun t ↦ ((2:ℝ)^(t+1))⁻¹ • g (Nat.nth Nat.Prime t) := by
    apply Summable.of_norm
    apply Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) _ ErdosPrimeSeries.summable_primeSeries
    intro t
    rw [norm_smul,Real.norm_of_nonneg (by positivity),←div_eq_inv_mul]
    exact div_le_div_of_nonneg_right (hg _ (Nat.prime_nth_prime _)) (by positivity)
  have H := hr.ofReal.add (hi.ofReal.mul_const Complex.I)
  convert H using 1
  · funext X
    apply Complex.ext
    · simp [complexMean,mean,Complex.smul_re,Complex.re_sum,div_eq_mul_inv]
      ring
    · simp [complexMean,mean,Complex.smul_im,Complex.im_sum,div_eq_mul_inv]
      ring
  · congr 1
    apply Complex.ext
    · rw [Complex.re_tsum hs]
      simp only [Complex.smul_re, smul_eq_mul, Complex.add_re, Complex.mul_I_re,
        Complex.ofReal_re, Complex.ofReal_im, neg_zero, add_zero, zero_add, div_eq_inv_mul]
    · rw [Complex.im_tsum hs]
      simp only [Complex.smul_im, smul_eq_mul, Complex.add_im, Complex.mul_I_im,
        Complex.ofReal_re, Complex.ofReal_im, neg_zero, add_zero, zero_add, div_eq_inv_mul]

/-- Character-weighted least quadratic nonresidue mean, for every modulus and
complex Dirichlet character, including imprimitive characters. -/
theorem tendsto_characterMean {m : ℕ} (χ : DirichletCharacter ℂ m) :
    Tendsto (complexMean fun q ↦ (q:ℝ) • χ (q : ZMod m)) atTop
      (𝓝 (∑' t, ((2:ℝ)^(t+1))⁻¹ •
        ((Nat.nth Nat.Prime t : ℝ) • χ (Nat.nth Nat.Prime t : ZMod m)))) := by
  apply tendsto_complexMean
  intro p hp
  rw [norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) (χ.norm_le_one _)

end RokickiConstant.LeastNonresidueSieve
#print axioms RokickiConstant.LeastNonresidueSieve.tendsto_characterMean
