/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed
import RokickiConstant.General.CoordinateIndependence
import RokickiConstant.General.Diophantine

/-! # The prime-bit coordinates and the series of Erdős problem 251

The coefficients of the prime series are the full primes in increasing order. Taking only
their two lowest bits gives Rokicki's constant plus a rational offset. Adding the remaining
bits recovers the full series. A corollary of Chebyshev's lower bound for the prime count
supplies absolute convergence for the passage to the limit.

See P. Erdős, *On the irrationality of certain series: problems and results* (1988), p. 103.
-/

open Finset Filter Real
open scoped Topology

namespace RokickiConstant.ErdosPrimeSeries


/-- The series of Erdős problem 251, with first term `2 / 2`. -/
noncomputable def primeSeries : ℝ :=
  ∑' n : ℕ, (Nat.nth Nat.Prime n : ℝ) / 2 ^ (n + 1)

/-- Keep the initial prime two and retain the lowest `k` bits of every odd prime. -/
noncomputable def bitSection (k : ℕ) : ℝ :=
  1 + (∑' n : ℕ, ((oddPrime n % 2 ^ k : ℕ) : ℝ) / 2 ^ (n + 1)) / 2

/-- Each finite section evaluates the first `k` bit coordinates at their binary place weights. -/
theorem bitSection_eq_sum (k : ℕ) :
    bitSection k = 1 + (∑ j ∈ range k, (2 : ℝ) ^ j * Real.primeBitCoordinate j) / 2 := by
  have hs (j : ℕ) : Summable fun n : ℕ ↦ (primeBit j n : ℝ) / 2 ^ (n + 1) := by
    simpa using summable_binaryTail (primeBit_le_one j) 0
  have ht (n : ℕ) : ((oddPrime n % 2 ^ k : ℕ) : ℝ) / 2 ^ (n + 1) =
      ∑ j ∈ range k, (2 : ℝ) ^ j * (primeBit j n / 2 ^ (n + 1)) := by
    rw [oddPrime_mod_two_pow_eq_sum_primeBit]
    push_cast
    rw [Finset.sum_div]
    exact sum_congr rfl fun j _ ↦ by ring
  rw [bitSection, tsum_congr ht, Summable.tsum_finsetSum fun j _ ↦ (hs j).mul_left _]
  simp only [tsum_mul_left, Real.primeBitCoordinate]

/-- Keeping the two lowest bits gives three halves plus the original Rokicki constant. -/
theorem bitSection_two : bitSection 2 = 3 / 2 + Real.rokickiConstant := by
  rw [bitSection_eq_sum]
  simp [Finset.sum_range_succ, Real.primeBitCoordinate_zero, Real.primeBitCoordinate_one]
  ring

/-- Irrationality of the two-bit section follows already from the original result for ρ. -/
theorem irrational_bitSection_two : Irrational (bitSection 2) := by
  rw [bitSection_two]
  have h := (irrational_ratCast_add_iff (q := (3 / 2 : ℚ))).2 Real.irrational_rokickiConstant'
  norm_num at h ⊢
  exact h

/-- Under the prime-run theorem for the indicated modulus, every section with at least two
bits is irrational. The coefficient of the bit of weight two survives any rational shift. -/
theorem irrational_bitSection {k : ℕ} (hk : 2 ≤ k) (hrun : ShiuHypothesis (2 ^ k)) :
    Irrational (bitSection k) := by
  rintro ⟨r, hr⟩
  let c (j : ℕ) : ℚ := 2 ^ j + if j = 0 then 2 - 2 * r else 0
  have hsum : ∑ j ∈ range k, (c j : ℝ) * Real.primeBitCoordinate j = 0 := by
    have hzero : 0 ∈ range k := mem_range.mpr (by omega)
    have he (j : ℕ) : (c j : ℝ) * Real.primeBitCoordinate j =
        (2 : ℝ) ^ j * Real.primeBitCoordinate j +
          (if j = 0 then (2 - 2 * r) * Real.primeBitCoordinate j else 0) := by
      by_cases h : j = 0 <;> simp [c, h, add_mul]
    rw [sum_congr rfl fun j _ ↦ he j, sum_add_distrib, sum_ite_eq']
    simp only [hzero, ↓reduceIte, Real.primeBitCoordinate_zero, mul_one]
    rw [bitSection_eq_sum] at hr
    linarith
  have hh := hrun.eq_zero_of_sum_mul_primeBitCoordinate_eq_zero (s := range k)
    (fun j hj ↦ mem_range.mp hj) hsum (j := 1) (mem_range.mpr (by omega))
  norm_num [c] at hh

/-- A quadratic majorant for the zero-based odd primes, from Chebyshev’s lower bound. -/
theorem oddPrime_le_sq (n : ℕ) : (oddPrime n : ℝ) ≤ 16 * ((n : ℝ) + 4) ^ 2 := by
  rcases n with _ | n
  · rw [oddPrime_zero]
    norm_num
  set p := oddPrime (n + 1)
  have hp₄ : 4 ≤ p := by
    have h := oddPrime_strictMono (show 0 < n + 1 by omega)
    rw [oddPrime_zero] at h
    omega
  have hp : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hb := Chebyshev.pi_ge p
  rw [div_le_iff₀ (log_pos (by exact_mod_cast (by omega : 1 < p))),
    show p.primeCounting = n + 1 + 2 from primeCounting_oddPrime _] at hb
  push_cast at hb ⊢
  have hs : 0 < √(p : ℝ) := sqrt_pos.2 hp
  have hsq := sq_sqrt hp.le
  have hl : log (p : ℝ) ≤ 2 * √(p : ℝ) := by
    calc
      _ = 2 * log (√(p : ℝ)) := by rw [log_sqrt hp.le]; ring
      _ ≤ _ := by linarith [log_le_sub_one_of_pos hs]
  have hlog : (1 : ℝ) ≤ 2 * log 2 := by linarith [log_two_gt_d9]
  have hl₁ : log ((p : ℝ) + 1) ≤ 2 * log (p : ℝ) := by
    have hp' : (4 : ℝ) ≤ p := by exact_mod_cast hp₄
    calc
      _ ≤ log ((p : ℝ)^2) := log_le_log (by positivity) (by nlinarith)
      _ = _ := by rw [log_pow]; norm_num
  have hb' : (p : ℝ) * log 2 ≤ ((n : ℝ) + 1 + 4) * log p := by linarith
  have hroot : √(p : ℝ) ≤ 4 * ((n : ℝ) + 1 + 4) := by
    apply le_of_mul_le_mul_right (a := √(p : ℝ)) _ hs
    nlinarith [mul_le_mul_of_nonneg_left hlog hp.le,
      mul_le_mul_of_nonneg_left hl (show 0 ≤ (n : ℝ) + 1 + 4 by positivity)]
  nlinarith [sq_nonneg (√(p : ℝ) - 4 * ((n : ℝ) + 1 + 4)),
    mul_self_le_mul_self hs.le hroot]

private theorem summable_weighted_oddPrime :
    Summable fun n : ℕ ↦ (oddPrime n : ℝ) / 2 ^ (n + 1) := by
  let r : ℝ := 1 / 2
  have hr : ‖r‖ < 1 := by norm_num [r]
  let g (k : ℕ) := fun n : ℕ ↦ (n : ℝ) ^ k * r ^ n
  have hg (k) : Summable (g k) := summable_pow_mul_geometric_of_norm_lt_one k hr
  have hs := ((hg 2).mul_left 16).add (((hg 1).mul_left 128).add ((hg 0).mul_left 256))
  apply Summable.of_nonneg_of_le (fun n ↦ by positivity) _ hs
  intro n
  change (oddPrime n : ℝ) / 2 ^ (n + 1) ≤
    16 * ((n : ℝ) ^ 2 * r ^ n) + (128 * ((n : ℝ) ^ 1 * r ^ n) + 256 * ((n : ℝ) ^ 0 * r ^ n))
  dsimp [r]
  rw [one_div_pow, pow_succ]
  have h := oddPrime_le_sq n
  field_simp
  nlinarith

/-- The terms of the prime series are summable. -/
theorem summable_primeSeries :
    Summable fun n : ℕ ↦ (Nat.nth Nat.Prime n : ℝ) / 2 ^ (n + 1) := by
  refine (summable_nat_add_iff 1).mp
    ((summable_weighted_oddPrime.div_const 2).congr fun n ↦ ?_)
  simp only [oddPrime, pow_succ (2 : ℝ) (n + 1), div_div]

/-- The prime series converges to its value. -/
theorem hasSum_primeSeries :
    HasSum (fun n : ℕ ↦ (Nat.nth Nat.Prime n : ℝ) / 2 ^ (n + 1)) primeSeries :=
  summable_primeSeries.hasSum

private theorem primeSeries_eq :
    primeSeries = 1 + (∑' n : ℕ, (oddPrime n : ℝ) / 2 ^ (n + 1)) / 2 := by
  let f := fun n : ℕ ↦ (Nat.nth Nat.Prime n : ℝ) / 2 ^ (n + 1)
  have hf (n : ℕ) : f (n + 1) = ((oddPrime n : ℝ) / 2 ^ (n + 1)) / 2 := by
    simp only [f, oddPrime, pow_succ (2 : ℝ) (n + 1), div_div]
  change ∑' n, f n = _
  rw [summable_primeSeries.tsum_eq_zero_add, tsum_congr hf, tsum_div_const]
  norm_num [f, Nat.nth_prime_zero_eq_two]

/-- Increasing the number of retained bits recovers the full prime series. -/
theorem tendsto_bitSection : Tendsto bitSection atTop (𝓝 primeSeries) := by
  let f := fun (k n : ℕ) ↦ ((oddPrime n % 2 ^ k : ℕ) : ℝ) / 2 ^ (n + 1)
  have h := tendsto_tsum_of_dominated_convergence (𝓕 := atTop) (f := f) summable_weighted_oddPrime
    (g := fun n : ℕ ↦ (oddPrime n : ℝ) / 2 ^ (n + 1))
  have he (n : ℕ) : ∀ᶠ k : ℕ in atTop, f k n = (oddPrime n : ℝ) / 2 ^ (n + 1) := by
    filter_upwards [eventually_ge_atTop (oddPrime n)] with k hk
    simp only [f, Nat.mod_eq_of_lt (hk.trans_lt (Nat.lt_two_pow_self))]
  have hb : ∀ᶠ k in atTop, ∀ n, ‖f k n‖ ≤ (oddPrime n : ℝ) / 2 ^ (n + 1) := by
    exact Eventually.of_forall fun k n ↦ by
      rw [Real.norm_of_nonneg (by dsimp [f]; positivity)]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr <| Nat.mod_le ..) (by positivity)
  rw [primeSeries_eq]
  have hlim := h (fun n ↦ tendsto_const_nhds.congr'
    (Filter.Eventually.mono (he n) fun _ h ↦ h.symm)) hb
  exact tendsto_const_nhds.add (hlim.div_const 2)

/-- The series across bit positions converges to twice the odd-prime contribution. -/
theorem hasSum_weighted_primeBitCoordinate :
    HasSum (fun j : ℕ ↦ (2 : ℝ) ^ j * Real.primeBitCoordinate j) (2 * (primeSeries - 1)) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun j ↦
    mul_nonneg (by positivity) (Real.primeBitCoordinate_mem_Icc j).1) _).2
  exact (tendsto_const_nhds.mul (tendsto_bitSection.sub_const 1)).congr fun k ↦ by
    rw [bitSection_eq_sum]; ring

/-- Collecting the prime series by bit position recovers the weighted sum of the coordinates. -/
theorem primeSeries_eq_tsum_primeBitCoordinate :
    primeSeries = 1 + (∑' j : ℕ, (2 : ℝ) ^ j * Real.primeBitCoordinate j) / 2 := by
  rw [hasSum_weighted_primeBitCoordinate.tsum_eq]
  ring

end RokickiConstant.ErdosPrimeSeries
