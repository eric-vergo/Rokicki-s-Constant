/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.external.TenthRankDensities
import RokickiConstant.General.Irrational

/-! # Infinite sums of the corrected rank masses for tenth-power eligibility -/

open Filter Finset
namespace RokickiConstant.TenthNonresidue

private theorem weight_sum (s : ℕ) (hs : 1 < s) (A : ℕ → Prop) [DecidablePred A] :
    (∑' t, if A t then weight s t else 0) =
      (∑' t, if A t then (s : ℝ)⁻¹ ^ t else 0) -
        (if A 0 then 1 / 2 else 0) - (if A 1 then (s : ℝ)⁻¹ else 0) := by
  let g (t : ℕ) : ℝ := if A t then (s : ℝ)⁻¹ ^ t else 0
  let f (t : ℕ) : ℝ := if A t then weight s t else 0
  have hr : (s : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hs)
  have hg : Summable g := Summable.of_nonneg_of_le (fun t ↦ by dsimp [g]; split <;> positivity)
    (fun t ↦ by dsimp [g]; split <;> first | exact le_rfl | positivity)
    (summable_geometric_of_lt_one (by positivity : 0 ≤ (s : ℝ)⁻¹) hr)
  have he : ∀ t : ℕ, f (t + 2) = g (t + 2) := fun t ↦ by simp [f, g, weight]
  have hf : Summable f := hg.congr_cofinite (by
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop 2] with t ht
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le ht
    simpa [Nat.add_comm] using (he u).symm)
  change ∑' t, f t = ∑' t, g t - _ - _
  rw [← hf.sum_add_tsum_nat_add 2, ← hg.sum_add_tsum_nat_add 2,
    tsum_congr he]
  by_cases h₀ : A 0 <;> by_cases h₁ : A 1 <;> simp [Finset.sum_range_succ, f, g, weight, h₀, h₁] <;> ring

/-- The class-three mass after t successive s-power tests, for s = 2 or 10. -/
theorem class_mass (s : ℕ) (hs : 1 < s) :
    (∑' t, if oddPrime t % 4 = 3 then weight s t else 0) =
      (s : ℝ) * Real.rokickiConstantBase s - 1 / 2 := by
  rw [weight_sum s hs]
  have h1 : oddPrime 1 = 5 := Nat.nth_prime_two_eq_five
  norm_num [oddPrime_zero, h1]
  unfold Real.rokickiConstantBase
  rw [← tsum_mul_left]
  apply tsum_congr
  intro t
  have hn : (s : ℝ) ≠ 0 := by exact_mod_cast (show s ≠ 0 by omega)
  by_cases h : Nat.nth Nat.Prime (t + 1) % 4 = 3
  · simp [Real.rokickiDigit, oddPrime, h, pow_succ, div_eq_mul_inv]
    field_simp
  · simp [Real.rokickiDigit, oddPrime, h]

/-- Coincidence on tenth-power eligible primes has mass 23/45. -/
theorem coincidence_mass : (∑' t, weight 10 t) = 23 / 45 := by
  have h := weight_sum 10 (by decide) (fun _ ↦ True)
  simp only [ite_true, Nat.cast_ofNat] at h
  rw [tsum_geometric_of_lt_one (by norm_num : 0 ≤ (10 : ℝ)⁻¹)
    (by norm_num : (10 : ℝ)⁻¹ < 1)] at h
  norm_num at h
  exact h

end RokickiConstant.TenthNonresidue
