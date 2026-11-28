/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PrimeExponentFunctionTargets

/-! # Prime-exponent series on the boundary of the unit disk -/

open Finset Filter Complex
open scoped Topology

namespace RokickiConstant.ErdosPrimeSeries

private theorem hasSum_weight :
    HasSum (fun n : ℕ ↦ 1 / (2 : ℝ) ^ (n+1)) 1 := by
  convert hasSum_geometric_two' 1 using 1
  funext n
  rw [pow_succ]
  ring

private theorem summable_at {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Summable (fun n : ℕ ↦ z ^ Nat.nth Nat.Prime n / 2 ^ (n+1)) := by
  apply Summable.of_norm_bounded hasSum_weight.summable
  intro n
  rw [norm_div, norm_pow, norm_pow, Complex.norm_ofNat]
  exact div_le_div_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hz) (by positivity)

/-- The imaginary-unit value of the prime-exponent series reads the original digit series. -/
theorem primeExponentAtI : PrimeExponentAtI := by
  let f (n : ℕ) := I ^ Nat.nth Nat.Prime n / 2 ^ (n+1)
  have h₁ : HasSum (fun n : ℕ ↦ 1 / (2 : ℂ) ^ (n+1)) 1 := by
    simpa using Complex.hasSum_ofReal.mpr hasSum_weight
  have hρ : HasSum (fun n : ℕ ↦ (Real.rokickiDigit n : ℂ) / 2 ^ (n+1))
      (Real.rokickiConstant : ℂ) := by
    have hh : HasSum (fun n : ℕ ↦ (Real.rokickiDigit n : ℝ) / 2 ^ (n+1)) Real.rokickiConstant :=
      (by simpa using summable_binaryTail Real.rokickiDigit_le_one 0 : Summable _).hasSum
    simpa using Complex.hasSum_ofReal.mpr hh
  have he (n : ℕ) : I ^ oddPrime n = I * (1 - 2 * Real.rokickiDigit n) := by
    rw [I_pow_eq_pow_mod]
    rcases oddPrime_mod_four n with hn | hn
    · rw [hn, Real.rokickiDigit_eq_zero_iff.mpr hn]
      simp
    · rw [hn, Real.rokickiDigit_eq_one_iff.mpr hn, I_pow_three]
      ring
  have ht : HasSum (fun n ↦ f (n+1)) (I * (1 - 2 * Real.rokickiConstant) / 2) := by
    apply (((h₁.sub (hρ.mul_left 2)).mul_left I).div_const 2).congr_fun
    intro n
    dsimp [f]
    change I ^ oddPrime n / 2 ^ (n + 1 + 1) = _
    rw [he, pow_succ (2 : ℂ) (n+1)]
    ring
  change (∑' n, f n) = _
  rw [(summable_at (z := I) (by simp)).tsum_eq_zero_add, ht.tsum_eq]
  simp only [Nat.nth_prime_zero_eq_two, I_sq, zero_add, pow_one]
  ring

private noncomputable def radialTerm (r : ℝ) (n : ℕ) : ℝ :=
  (∑ j ∈ range (Nat.nth Nat.Prime n), r ^ j) / 2 ^ (n+1)

private theorem radialTerm_bound {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (n : ℕ) :
    ‖radialTerm r n‖ ≤ (Nat.nth Nat.Prime n : ℝ) / 2 ^ (n+1) := by
  rw [Real.norm_of_nonneg (show 0 ≤ radialTerm r n by unfold radialTerm; positivity)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ ≤ ∑ _j ∈ range (Nat.nth Nat.Prime n), (1 : ℝ) :=
      sum_le_sum fun j _ ↦ pow_le_one₀ hr hr'
    _ = _ := by simp

/-- The limit of the inward radial secant at 1 equals the prime series. -/
theorem primeExponentRadialDerivative : PrimeExponentRadialDerivative := by
  have hlo : ∀ᶠ r : ℝ in 𝓝[<] 1, 0 ≤ r :=
    (le_mem_nhds (by norm_num : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  have hhi : ∀ᶠ r : ℝ in 𝓝[<] 1, r < 1 := self_mem_nhdsWithin
  have ht : Tendsto (fun r ↦ ∑' n, radialTerm r n) (𝓝[<] 1) (𝓝 primeSeries) := by
    apply tendsto_tsum_of_dominated_convergence summable_primeSeries (g := fun n : ℕ ↦
      (Nat.nth Nat.Prime n : ℝ) / 2 ^ (n + 1))
    · intro n
      have hc : Continuous (fun r : ℝ ↦ radialTerm r n) := by unfold radialTerm; fun_prop
      simpa [radialTerm] using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [hlo,hhi] with r hr hr' n
      exact radialTerm_bound hr hr'.le n
  apply (Complex.continuous_ofReal.continuousAt.tendsto.comp ht).congr'
  filter_upwards [hlo,hhi] with r hr hr'
  have hn : (1 - (r : ℂ)) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hr'.ne.symm)
  have hs := summable_at (z := (r : ℂ)) (by simpa [abs_of_nonneg hr] using hr'.le)
  change ((∑' n, radialTerm r n : ℝ) : ℂ) = _
  rw [Complex.ofReal_tsum, primeExponentFunction, primeExponentFunction,
    ← (summable_at (z := 1) (by simp)).tsum_sub hs, ← tsum_div_const]
  apply tsum_congr
  intro n
  simp only [radialTerm, Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_pow,
    Complex.ofReal_ofNat, one_pow]
  have hg := geom_sum_mul_neg (r : ℂ) (Nat.nth Nat.Prime n)
  field_simp
  linear_combination hg

end RokickiConstant.ErdosPrimeSeries
