/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Data.Nat.GCD.Basic

/-! # Restricted harmonic weights for a fixed tuple sieve -/

open Finset
namespace RokickiConstant.PrimeTupleSelberg

/-- Positive integers up to Y avoiding the fixed bad-prime modulus. -/
def harmonicSupport (M Y : ℕ) : Finset ℕ := (Icc 1 Y).filter (·.Coprime M)

/-- Total reciprocal mass of a finite set of integers. -/
noncomputable def reciprocalMass (s : Finset ℕ) : ℝ := ∑ n ∈ s, (n : ℝ)⁻¹

/-- Harmonic mass on multiples of d is at most 1/d of the whole restricted
mass, uniformly in the cutoff and in which small primes were removed. -/
theorem reciprocalMass_multiples_le (M Y : ℕ) {d : ℕ} (hd : 0 < d) :
    reciprocalMass ((harmonicSupport M Y).filter (d ∣ ·)) ≤
      (d : ℝ)⁻¹ * reciprocalMass (harmonicSupport M Y) := by
  classical
  let S := harmonicSupport M Y
  have hsub : S.filter (d ∣ ·) ⊆ S.image (d * ·) := by
    intro n hn
    obtain ⟨hnS, b, rfl⟩ := mem_filter.mp hn
    obtain ⟨hb, hcop⟩ := mem_filter.mp hnS
    obtain ⟨hb₀, hbY⟩ := mem_Icc.mp hb
    apply mem_image.mpr
    refine ⟨b, mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩, rfl⟩
    · by_contra! h
      simp [show b = 0 by omega] at hb₀
    · exact (Nat.le_mul_of_pos_left b hd).trans hbY
    · exact hcop.of_dvd_left (dvd_mul_left b d)
  calc
    _ ≤ reciprocalMass (S.image (d * ·)) :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)
    _ = _ := by
      rw [reciprocalMass, sum_image (fun a _ b _ h ↦ Nat.eq_of_mul_eq_mul_left hd h)]
      simp [S, reciprocalMass, mul_sum, mul_comm]

/-- The single progression 1 modulo M already supplies logarithmic mass. -/
theorem log_le_mul_reciprocalMass {M N Y : ℕ} (hM : 0 < M) (hY : M * N ≤ Y) :
    Real.log (N + 1 : ℕ) ≤ M * reciprocalMass (harmonicSupport M Y) := by
  classical
  let f := fun i : ℕ ↦ M * i + 1
  have hf : Function.Injective f := by
    intro a b h
    apply Nat.eq_of_mul_eq_mul_left hM
    exact Nat.add_right_cancel h
  have hsub : (range N).image f ⊆ harmonicSupport M Y := by
    intro n hn
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hn
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by dsimp [f]; omega, ?_⟩, ?_⟩
    · calc
        _ ≤ M * (i + 1) := by dsimp [f]; rw [Nat.mul_succ]; omega
        _ ≤ M * N := Nat.mul_le_mul_left _ (mem_range.mp hi)
        _ ≤ Y := hY
    · simp [f, Nat.coprime_mul_left_add_left]
  have hmass : reciprocalMass ((range N).image f) ≤ reciprocalMass (harmonicSupport M Y) :=
    sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)
  calc
    _ ≤ (harmonic N : ℝ) := log_add_one_le_harmonic _
    _ ≤ M * reciprocalMass ((range N).image f) := by
      rw [reciprocalMass, sum_image hf.injOn, mul_sum, harmonic]
      push_cast
      apply sum_le_sum
      intro i hi
      have hi' : (0 : ℝ) < i + 1 := by positivity
      have hf' : (0 : ℝ) < f i := by dsimp [f]; positivity
      have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
      rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ hi' hf']
      dsimp [f]
      push_cast
      nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_left hmass (Nat.cast_nonneg _)

/-- Arbitrary simultaneous coordinate divisibility conditions cost at most
the product of their inverse moduli. In particular both one square divisor
and the same divisor in two coordinates cost at most its inverse square. -/
theorem reciprocalMass_tuple_multiples_le {r : ℕ} (M Y : ℕ) (d : Fin r → ℕ)
    (hd : ∀ i, 0 < d i) :
    ∑ t ∈ Fintype.piFinset (fun i ↦ (harmonicSupport M Y).filter (d i ∣ ·)),
      (∏ i, (t i : ℝ)⁻¹) ≤ (∏ i, (d i : ℝ)⁻¹) * reciprocalMass (harmonicSupport M Y) ^ r := by
  classical
  rw [← Finset.prod_univ_sum _ (fun (_ : Fin r) (j : ℕ) ↦ (j : ℝ)⁻¹)]
  calc
    _ ≤ ∏ i, ((d i : ℝ)⁻¹ * reciprocalMass (harmonicSupport M Y)) := by
      apply Finset.prod_le_prod₀
      · intro i hi
        exact sum_nonneg fun _ _ ↦ by positivity
      · intro i hi
        exact reciprocalMass_multiples_le M Y (hd i)
    _ = _ := by simp [Finset.prod_mul_distrib]

end RokickiConstant.PrimeTupleSelberg

#print axioms RokickiConstant.PrimeTupleSelberg.reciprocalMass_tuple_multiples_le
#print axioms RokickiConstant.PrimeTupleSelberg.log_le_mul_reciprocalMass
