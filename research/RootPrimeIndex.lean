/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.RootDiscrepancy
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Transferring the square-root discrepancy from prime height to digit index -/

open Filter Real Finset
open scoped Topology

namespace RokickiConstant.Stammer

private theorem eventually_cutoff :
    ∀ᶠ n : ℕ in atTop, let x : ℝ := (oddPrime n - 1 : ℕ);
      x ≤ (8 / log 2) * n * log n ∧ log x ≤ 2 * log n := by
  let x (n : ℕ) := oddPrime n - 1
  have hx : Tendsto x atTop atTop := (tendsto_sub_atTop_nat 1).comp oddPrime_strictMono.tendsto_atTop
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have hs := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/2)).bound
    (show 0 < log 2 / 4 by positivity)
  filter_upwards [(tendsto_natCast_atTop_atTop.comp hx).eventually hs, hx.eventually_ge_atTop 2,
    eventually_ge_atTop 1] with n hsmall hx2 hn
  have hxgt : (1:ℝ) < x n := by exact_mod_cast (by omega : 1 < x n)
  have hln := log_pos hxgt
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  change ‖log (x n)‖ ≤ log 2 / 4 * ‖(x n : ℝ)^(1/2 : ℝ)‖ at hsmall
  rw [← sqrt_eq_rpow, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hln,
    abs_of_nonneg (sqrt_nonneg _)] at hsmall
  have hπ : (x n).primeCounting = n+1 := by
    dsimp [x]; rw [Nat.primeCounting_sub_one, oddPrime, Nat.primeCounting'_nth_eq]
  have hp := Chebyshev.pi_ge (x n)
  rw [hπ, Nat.cast_add, Nat.cast_one] at hp
  have hlog : log ((x n : ℝ)+1) ≤ 2 * log (x n) := by
    rw [two_mul, ← log_mul (by positivity) (by positivity)]
    apply log_le_log (by positivity)
    have : (2 : ℝ) ≤ x n := by exact_mod_cast hx2
    nlinarith
  have hxl : (x n : ℝ) * log 2 ≤ 4 * n * log (x n) := by
    nlinarith [(div_le_iff₀ hln).mp hp, mul_nonneg (sub_nonneg.mpr hn') hln.le]
  have hsq := sq_sqrt (Nat.cast_nonneg (x n) : (0:ℝ) ≤ x n)
  have hr : sqrt (x n) ≤ n := by
    have ht := mul_le_mul_of_nonneg_left hsmall (show 0 ≤ 4*(n:ℝ) by positivity)
    have hxpos : 0 < sqrt (x n) := sqrt_pos.2 (by positivity)
    by_contra! h
    have h' := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right h hxpos) h₂
    nlinarith [congrArg (fun t : ℝ ↦ t * log 2) hsq]
  have hl : log (x n) ≤ 2 * log n := by
    rw [← Nat.cast_ofNat (R:=ℝ) (n:=2), ← log_pow]
    apply log_le_log (by positivity)
    nlinarith [sq_nonneg (sqrt (x n) - n), mul_self_le_mul_self (sqrt_nonneg _) hr]
  refine ⟨?_, hl⟩
  change (x n : ℝ) ≤ _
  apply (mul_le_mul_iff_of_pos_right h₂).mp
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg n)]

/-- A square-root times logarithm bound at the first excluded odd prime gives the
uniform index bound, including endpoints before the analytic estimate starts. -/
theorem rootPrefixBound_of_height {A : ℝ} (hA : 0 < A)
    (h : ∀ᶠ n : ℕ in atTop, let x : ℝ := (oddPrime n - 1 : ℕ);
      |excess 0 n| ≤ A * sqrt x * log x) : rootPrefixBound := by
  let K := 8 / log 2
  have hK : 0 < K := by dsimp [K]; positivity
  have hbd : ∀ᶠ n : ℕ in atTop, |excess 0 n| ≤ (2*A*sqrt K) * rootIndexError n := by
    filter_upwards [h, eventually_cutoff, eventually_ge_atTop 1] with n hn hc h₁
    let x : ℝ := (oddPrime n - 1 : ℕ)
    have hl : 0 ≤ log n := log_nonneg (by exact_mod_cast h₁)
    obtain ⟨hx, hlog⟩ := hc
    change x ≤ K * n * log n at hx
    change log x ≤ 2 * log n at hlog
    have hs := sqrt_le_sqrt hx
    rw [sqrt_mul (by positivity), sqrt_mul hK.le] at hs
    calc
      _ ≤ A * sqrt x * log x := hn
      _ ≤ (A * (sqrt K * sqrt n * sqrt (log n))) * (2 * log n) := by gcongr
      _ = _ := by unfold rootIndexError; ring
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.mp hbd
  let E := ∑ i ∈ range n₀, |excess 0 i|
  have hE : 0 ≤ E := sum_nonneg fun i _ ↦ abs_nonneg _
  refine ⟨2*A*sqrt K + E, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1] with N hN hlN
  intro n hn
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hscale : 1 ≤ rootIndexError N := by
    exact one_le_mul_of_one_le_of_one_le (by simpa using sqrt_le_sqrt hN')
      (one_le_mul_of_one_le_of_one_le (by simpa using sqrt_le_sqrt hlN) hlN)
  by_cases hsmall : n < n₀
  · have h₁ : |excess 0 n| ≤ E := single_le_sum (fun i _ ↦ abs_nonneg (excess 0 i)) (mem_range.mpr hsmall)
    nlinarith [mul_nonneg (show 0 ≤ 2*A*sqrt K by positivity) (by linarith : 0 ≤ rootIndexError N),
      mul_nonneg hE (sub_nonneg.mpr hscale)]
  · have hmon : rootIndexError n ≤ rootIndexError N := by
      by_cases hz : n = 0
      · simp [hz, rootIndexError] at *; positivity
      have h₁ : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      have hnN : (n:ℝ) ≤ N := by exact_mod_cast hn
      have hl := log_le_log (by positivity : (0:ℝ)<n) hnN
      unfold rootIndexError
      gcongr
    calc
      _ ≤ (2*A*sqrt K) * rootIndexError n := hn₀ n (by omega)
      _ ≤ (2*A*sqrt K) * rootIndexError N := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg hE (by linarith : 0 ≤ rootIndexError N)]

end RokickiConstant.Stammer
