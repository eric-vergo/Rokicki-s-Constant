/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PrimeCountThresholdTargets

/-! # Threshold sums for the omitted bits of the Erdős prime series -/

open Finset
namespace RokickiConstant.ErdosPrimeSeries

private noncomputable def cell (k n m : ℕ) : ℝ :=
  if m < oddPrime n / 2 ^ k then 1 / 2 ^ (n + 2) else 0

private theorem row (k n : ℕ) :
    HasSum (cell k n) ((oddPrime n / 2 ^ k : ℕ) / (2 : ℝ) ^ (n + 2)) := by
  have hh : HasSum (cell k n) (∑ i ∈ range (oddPrime n / 2 ^ k), cell k n i) :=
    hasSum_sum_of_ne_finset_zero (s := range (oddPrime n / 2 ^ k))
    (f := cell k n) (fun i hi ↦ by simp only [mem_range] at hi; simp [cell, hi])
  convert hh using 1
  rw [Finset.sum_congr rfl (g := fun _ ↦ 1 / (2 : ℝ) ^ (n + 2))
    (fun i hi ↦ by simp [cell, mem_range.mp hi])]
  simp [div_eq_mul_inv]

private theorem column (k m : ℕ) (hk : 1 ≤ k) :
    HasSum (fun n ↦ cell k n m) (thresholdMass k m) := by
  let x := (m + 1) * 2 ^ k
  have h2 : 2 ≤ x := by
    have hpow : 2 ≤ 2 ^ k := Nat.le_self_pow (by omega) _
    exact hpow.trans (Nat.le_mul_of_pos_left _ (by omega))
  have ha : 1 ≤ x.primeCounting :=
    (show 1 ≤ (2 : ℕ).primeCounting by decide).trans (Nat.monotone_primeCounting h2)
  let a := x.primeCounting - 1
  have he (n : ℕ) : m < oddPrime n / 2 ^ k ↔ a ≤ n := by
    have hne : x ≠ oddPrime n := by
      intro h
      have heven : 2 ∣ x := dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega : k ≠ 0)) _
      rw [h] at heven
      rcases oddPrime_mod_four n with hh | hh <;> omega
    change m + 1 ≤ oddPrime n / 2 ^ k ↔ _
    rw [Nat.le_div_iff_mul_le (by positivity)]
    change x ≤ oddPrime n ↔ _
    have ht := oddPrime_le_iff_add_two_le_primeCounting (k := n) (x := x)
    dsimp [a]
    omega
  have tail : HasSum (fun n ↦ cell k (n + a) m) (thresholdMass k m) := by
    convert hasSum_geometric_two' (1 / (2 : ℝ) ^ (a + 1)) using 1
    · funext n
      simp only [cell, (he (n + a)).mpr (by omega), if_true]
      rw [show n + a + 2 = (a + 1) + n + 1 by omega, pow_succ, pow_add]
      ring
    · simp only [thresholdMass]
      change 1 / (2 : ℝ) ^ x.primeCounting = _
      have haa : a + 1 = x.primeCounting := by dsimp [a]; omega
      rw [haa]
  have hz : ∑ n ∈ range a, cell k n m = 0 := sum_eq_zero fun n hn ↦ by
    have hx : ¬ m < oddPrime n / 2 ^ k := fun h ↦ (not_le_of_gt (mem_range.mp hn)) ((he _).mp h)
    simp [cell, hx]
  have h := (hasSum_nat_add_iff (f := fun n ↦ cell k n m) a).mp tail
  simpa [hz] using h

private theorem summable_oddMass :
    Summable fun n : ℕ ↦ (oddPrime n : ℝ) / 2 ^ (n + 2) :=
  (summable_nat_add_iff 1).mpr summable_primeSeries

private theorem full_mass : primeSeries = 1 + ∑' n : ℕ, (oddPrime n : ℝ) / 2 ^ (n + 2) := by
  rw [primeSeries, summable_primeSeries.tsum_eq_zero_add]
  norm_num [oddPrime, Nat.nth_prime_zero_eq_two]

private theorem summable_cells (k : ℕ) : Summable (fun nm : ℕ × ℕ ↦ cell k nm.1 nm.2) := by
  apply (summable_prod_of_nonneg (fun nm ↦ by dsimp [cell]; split_ifs <;> positivity)).mpr
  refine ⟨fun n ↦ (row k n).summable, ?_⟩
  simp_rw [(row k _).tsum_eq]
  apply summable_oddMass.of_nonneg_of_le (fun n ↦ by positivity)
  intro n
  exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.div_le_self (oddPrime n) (2 ^ k))
    (by positivity)

/-- The threshold masses are summable, and count the omitted quotient of each odd prime. -/
theorem hasSum_thresholdMass {k : ℕ} (hk : 1 ≤ k) : HasSum (thresholdMass k)
    (∑' n : ℕ, (oddPrime n / 2 ^ k : ℕ) / (2 : ℝ) ^ (n + 2)) := by
  have hc (m : ℕ) := (column k m hk).tsum_eq
  have hr (n : ℕ) := (row k n).tsum_eq
  have hsum := (summable_cells k).prod_symm.prod
  change Summable (fun m ↦ ∑' n, cell k n m) at hsum
  simp_rw [hc] at hsum
  have hswap := Summable.tsum_comm (f := cell k) (summable_cells k)
  simp_rw [hc, hr] at hswap
  exact hswap ▸ hsum.hasSum

/-- Summing the prime counts at all positive multiples of the bit modulus gives the exact
omitted mass, including the initial prime two. -/
theorem positiveThresholdIdentity : PositiveThresholdIdentity := by
  intro k hk
  have hq := (hasSum_thresholdMass hk).tsum_eq
  have hmod : Summable fun n : ℕ ↦ (oddPrime n % 2 ^ k : ℕ) / (2 : ℝ) ^ (n + 1) := by
    apply (summable_oddMass.mul_left 2).of_nonneg_of_le (fun n ↦ by positivity)
    intro n
    rw [show n + 2 = n + 1 + 1 by omega, pow_succ]
    have hh : ((oddPrime n % 2 ^ k : ℕ) : ℝ) ≤ oddPrime n := by exact_mod_cast Nat.mod_le _ _
    apply le_trans (div_le_div_of_nonneg_right hh (by positivity)) (le_of_eq ?_)
    simp only [pow_succ]
    ring
  rw [full_mass, bitSection, hq, ← tsum_div_const, ← tsum_mul_left]
  have hd := summable_oddMass.tsum_sub (hmod.div_const 2)
  calc
    _ = ∑' n : ℕ, ((oddPrime n : ℝ) / 2 ^ (n + 2) -
        ((oddPrime n % 2 ^ k : ℕ) / (2 : ℝ) ^ (n + 1)) / 2) := by rw [hd]; ring
    _ = _ := tsum_congr fun n ↦ by
      have hh := congrArg (fun v : ℕ ↦ (v : ℝ)) (Nat.mod_add_div (oddPrime n) (2 ^ k))
      push_cast at hh
      rw [show n + 2 = n + 1 + 1 by omega, pow_succ]
      field_simp
      nlinarith

/-- Alternating signs pick out the individual bit from the two successive remainders. -/
theorem alternatingThresholdIdentity : AlternatingThresholdIdentity := by
  intro k hk
  let t := thresholdMass k
  have ht : Summable t := (hasSum_thresholdMass hk).summable
  have he : Summable (fun n ↦ t (2 * n)) := ht.comp_injective (fun _ _ h ↦ by omega)
  have ho : Summable (fun n ↦ t (2 * n + 1)) := ht.comp_injective (fun _ _ h ↦ by omega)
  have hs : ∑' n, t n = (∑' n, t (2 * n)) + ∑' n, t (2 * n + 1) :=
    (tsum_even_add_odd he ho).symm
  have ha : ∑' n, (-1 : ℝ) ^ n * t n = (∑' n, t (2 * n)) - ∑' n, t (2 * n + 1) := by
    have h₁ : HasSum (fun n ↦ (-1 : ℝ) ^ (2 * n) * t (2 * n)) (∑' n, t (2 * n)) := by
      simpa [pow_mul] using he.hasSum
    have h₂ : HasSum (fun n ↦ (-1 : ℝ) ^ (2 * n + 1) * t (2 * n + 1)) (-(∑' n, t (2 * n + 1))) := by
      simpa [pow_succ, pow_mul] using ho.hasSum.neg
    simpa [sub_eq_add_neg] using (h₁.even_add_odd (f := fun n ↦ (-1 : ℝ) ^ n * t n) h₂).tsum_eq
  have hm (n : ℕ) : thresholdMass (k + 1) n = t (2 * n + 1) := by
    simp only [t, thresholdMass, pow_succ]
    congr 3
    ring
  have h₁ := positiveThresholdIdentity k hk
  have h₂ := positiveThresholdIdentity (k + 1) (by omega)
  simp_rw [hm] at h₂
  change _ = 2 ^ k * ∑' n, t n at h₁
  rw [hs] at h₁
  rw [pow_succ] at h₂
  have hbit : bitSection (k + 1) - bitSection k = 2 ^ k * Real.primeBitCoordinate k / 2 := by
    rw [bitSection_eq_sum, bitSection_eq_sum, sum_range_succ]
    ring
  change _ = 2 * ∑' n, (-1 : ℝ) ^ n * t n
  rw [ha]
  apply mul_left_cancel₀ (by positivity : (2 : ℝ) ^ k ≠ 0)
  linarith only [h₁, h₂, hbit]

end RokickiConstant.ErdosPrimeSeries
