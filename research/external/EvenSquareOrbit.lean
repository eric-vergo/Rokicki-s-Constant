/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.external.EvenSquareOrbitTargets
import research.external.EvenSquareFrequency
import RokickiConstantPNT.DigitDensity
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-! # Mixed-radix decoding and the empirical distribution of the primorial orbit -/

open Filter Finset Topology
namespace RokickiConstant.EvenSquares

private theorem complement_mem (n : ℕ) :
    1 - modulus n * (downward - partialFrequency n) ∈ Set.Ioo (0 : ℝ) 1 := by
  have hp : 0 < (modulus n : ℝ) := by exact_mod_cast modulus_pos n
  obtain ⟨hl, hu⟩ := downward_tail n
  rw [← one_div, lt_div_iff₀ hp] at hu
  constructor <;> linarith [mul_pos hp hl]

theorem orbit_eq (n : ℕ) : orbit n = 1 - modulus n * (downward - partialFrequency n) := by
  obtain ⟨hl, hu⟩ := complement_mem n
  obtain ⟨z, hz⟩ := integral_partial n
  refine Int.fract_eq_iff.mpr ⟨hl.le, hu, (∏ i ∈ range n, oddPrime i : ℕ) - 1 - z, ?_⟩
  push_cast
  rw [← hz, modulus]
  push_cast
  ring

theorem orbit_mem (n : ℕ) : orbit n ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [orbit_eq]
  exact complement_mem n

theorem orbit_step (n : ℕ) :
    (oddPrime n : ℝ) * orbit n = ((oddPrime n : ℝ) - 1) * Real.rokickiDigit n + orbit (n + 1) := by
  have hm : (modulus n : ℝ) ≠ 0 := by exact_mod_cast (modulus_pos n).ne'
  have hp : (oddPrime n : ℝ) ≠ 0 := by exact_mod_cast (oddPrime_pos n).ne'
  rw [orbit_eq, orbit_eq, partial_succ, modulus_succ, Nat.cast_mul]
  have hd : Real.rokickiDigit n = if oddPrime n % 4 = 3 then 1 else 0 := rfl
  rw [hd]
  rcases oddPrime_mod_four n with h | h <;> norm_num [h] <;> field_simp
  ring

/-- One floor operation recovers the next prime digit up to its known scale. -/
theorem orbit_floor (n : ℕ) :
    ⌊(oddPrime n : ℝ) * orbit n⌋ = ((oddPrime n : ℤ) - 1) * Real.rokickiDigit n := by
  obtain ⟨hl, hu⟩ := orbit_mem (n + 1)
  rw [Int.floor_eq_iff, orbit_step]
  push_cast
  constructor <;> linarith

theorem orbit_close (n : ℕ) : |orbit n - Real.rokickiDigit n| < (oddPrime n : ℝ)⁻¹ := by
  have hp : 0 < (oddPrime n : ℝ) := by exact_mod_cast oddPrime_pos n
  obtain ⟨hl, hu⟩ := orbit_mem (n + 1)
  have hd : (Real.rokickiDigit n : ℝ) ≤ 1 := by exact_mod_cast Real.rokickiDigit_le_one n
  have he := orbit_step n
  rw [← one_div, lt_div_iff₀ hp, ← abs_of_pos hp, ← abs_mul, abs_lt]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (Real.rokickiDigit n)]

private theorem test_error {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto (fun n ↦ f (orbit n) - f (Real.rokickiDigit n)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨a, ha, ha'⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := 0)) ε hε
  obtain ⟨b, hb, hb'⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := 1)) ε hε
  have ht : Tendsto (fun n ↦ (oddPrime n : ℝ)⁻¹) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.comp oddPrime_strictMono.tendsto_atTop).inv_tendsto_atTop
  filter_upwards [ht.eventually (gt_mem_nhds (lt_min ha hb))] with n hn
  have h : dist (orbit n) (Real.rokickiDigit n : ℝ) < min a b := by
    rw [Real.dist_eq]
    exact (orbit_close n).trans hn
  rw [Real.dist_eq, sub_zero, ← Real.dist_eq]
  have hd := Real.rokickiDigit_le_one n
  rcases Nat.eq_zero_or_pos (Real.rokickiDigit n) with he | he
  · rw [he, Nat.cast_zero] at h ⊢
    exact ha' (h.trans_le (min_le_left _ _))
  · rw [show Real.rokickiDigit n = 1 by omega, Nat.cast_one] at h ⊢
    exact hb' (h.trans_le (min_le_right _ _))

/-- Against every continuous real test function the orbit converges in distribution
to half the point mass at zero plus half the point mass at one. -/
theorem orbit_mean (f : ℝ → ℝ) (hf : Continuous f) :
    Tendsto (fun N : ℕ ↦ (∑ i ∈ range N, f (orbit i)) / N) atTop (𝓝 ((f 0 + f 1) / 2)) := by
  have h := (test_error hf).cesaro.add
    ((PNT.tendsto_rokickiDigit_mean.mul_const (f 1 - f 0)).add_const (f 0))
  rw [show 0 + (1 / 2 * (f 1 - f 0) + f 0) = (f 0 + f 1) / 2 by ring] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hs : (∑ i ∈ range N, f (Real.rokickiDigit i)) =
      (∑ i ∈ range N, (Real.rokickiDigit i : ℝ)) * (f 1 - f 0) + N * f 0 := by
    rw [sum_mul, ← card_range N, ← nsmul_eq_mul, ← sum_const, card_range, ← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    unfold Real.rokickiDigit
    split <;> simp
  rw [sum_sub_distrib, hs]
  field_simp
  ring

/-- The exact floor decoder, its endpoint error and the limiting two-point measure. -/
theorem orbitLaw_proof : orbitLaw := ⟨orbit_floor, orbit_close, orbit_mean⟩

end RokickiConstant.EvenSquares
