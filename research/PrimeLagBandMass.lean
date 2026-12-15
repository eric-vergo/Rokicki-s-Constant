/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeLagBandPositive

/-! # A fixed truncation saves half of the complete prime mass -/

open Finset Real
namespace RokickiConstant.MarkedMoments.Lag.Band

private noncomputable def kept (N : ℕ) : ℝ := 1/2 + 1/(2*2^N)

private theorem kept_step (N : ℕ) : kept (N+1) ≤ kept N * (1 - 1/(4 * 2^N)) := by
  have h : (1:ℝ) ≤ 2^N := one_le_pow₀ (by norm_num)
  unfold kept
  rw [pow_succ]
  field_simp
  linarith

private theorem kept_product (y N : ℕ) :
    kept N * (∏ j ∈ range N, euler (primes y j)) ≤
      ∏ j ∈ range N, truncated (primes y j) (20+j) 1 := by
  have hp (j : ℕ) := euler_pos (B := primes y j)
    (fun _ h ↦ all_prime _ (primes_sub _ _ h))
  induction N with
  | zero => norm_num [kept]
  | succ N ih =>
    have hk : 0 < kept N := by unfold kept; positivity
    have he := prod_pos (s := range N) (fun i _ ↦ hp i)
    have hu : 0 ≤ 1-1/((4:ℝ)*2^N) := sub_nonneg.mpr
      (div_le_self zero_le_one (one_le_mul_of_one_le_of_one_le (by norm_num)
        (one_le_pow₀ (by norm_num))))
    rw [prod_range_succ,prod_range_succ]
    refine le_trans ?_ (mul_le_mul ih (positive_part y N) (mul_nonneg hu (hp _).le)
      ((mul_nonneg hk.le he.le).trans ih))
    exact (mul_le_mul_of_nonneg_right (kept_step N) (mul_nonneg he.le (hp _).le)).trans_eq
      (by ring)

theorem euler_bands (y : ℕ) :
    ∏ j ∈ range (y+1), euler (primes y j) = euler (allPrimes y) := by
  rw [← Fin.prod_univ_eq_prod_range]
  unfold euler
  rw [← prod_biUnion (prime_band_disjoint y),prime_band_cover]

theorem half_euler (y : ℕ) : euler (allPrimes y) / 2 ≤ test y 20 1 := by
  have h := kept_product y (y+1)
  rw [euler_bands] at h
  rw [div_eq_inv_mul]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (euler_pos all_prime).le) h
  unfold kept
  rw [← one_div]
  exact le_add_of_nonneg_right (by positivity)

theorem primeTestMassLaw_proof : primeTestMassLaw := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  refine ⟨2*exp 2*(1/log 2+42),by positivity,fun y hy ↦ ?_⟩
  have he := half_euler y
  refine ⟨(div_le_div_of_nonneg_right (log_le_euler y) (by norm_num : (0:ℝ) ≤ 2)).trans he,?_⟩
  rw [← euler_formula all_prime]
  have hs := he.trans (test_one_le (by omega : 1 ≤ y) 20)
  rw [Nat.cast_pow,Real.log_pow] at hs
  have h₁ : 1 ≤ (1/log 2) * log y := by
    rw [div_mul_eq_mul_div,one_mul]
    exact (one_le_div hl).mpr (Real.log_le_log (by norm_num) (by exact_mod_cast hy))
  push_cast at hs
  linarith only [hs,mul_le_mul_of_nonneg_left h₁ (exp_pos 2).le]

end RokickiConstant.MarkedMoments.Lag.Band
#print axioms RokickiConstant.MarkedMoments.Lag.Band.primeTestMassLaw_proof
