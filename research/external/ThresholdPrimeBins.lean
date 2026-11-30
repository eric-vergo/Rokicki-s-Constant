/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import ErdosProblems.Erdos696.PrimeCounting
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Uniform gaps between consecutive dyadic prime-count thresholds -/

open Filter Topology Real Set MeasureTheory Erdos696
namespace RokickiConstant.ErdosPrimeSeries

private theorem li_sub_lower {a b D : ℝ} (ha : 2 ≤ a) (hab : a ≤ b)
    (hb : log b ≤ D) (_hD : 0 < D) : (b-a)/D ≤ li b-li a := by
  have hf (x : ℝ) (hx : 2 ≤ x) : IntervalIntegrable (fun t : ℝ ↦ 1/log t) volume 2 x := by
    simpa only [one_div] using inv_log_intervalIntegrable hx
  have hfab := (hf b (ha.trans hab)).mono_set (c := a) (d := b) (by
    simpa only [uIcc_of_le hab, uIcc_of_le (ha.trans hab)] using Icc_subset_Icc_left (b := b) ha)
  have hadd := intervalIntegral.integral_add_adjacent_intervals (hf a ha) hfab
  change li a + (∫ t in a..b, 1/log t) = li b at hadd
  have hmono := intervalIntegral.integral_mono_on hab
    (intervalIntegrable_const (c := 1/D)) hfab (fun t ht ↦
      one_div_le_one_div_of_le (log_pos (show 1 < t by linarith [ht.1]))
        ((log_le_log (by linarith [ht.1]) ht.2).trans hb))
  rw [intervalIntegral.integral_const, smul_eq_mul, ← div_eq_mul_one_div] at hmono
  linarith

private theorem sw_bin_bound {c d k M y : ℝ} (hc : 0 < c) (hM : 0 < M)
    (hd : c * sqrt (log 2) = 2 * d) (hk : 0 ≤ k)
    (hl : k * log 2 ≤ log y) (hu : y ≤ 5 * exp (d * sqrt k) * M) :
    swError c y ≤ 5 * M * exp (-d * sqrt k) := by
  have hs := sqrt_le_sqrt hl
  rw [sqrt_mul hk, mul_comm (sqrt k)] at hs
  have hex : exp (-c * sqrt (log y)) ≤ exp (-(2*d) * sqrt k) := by
    apply exp_monotone
    linarith [mul_le_mul_of_nonneg_left hs hc.le,
      congrArg (fun z : ℝ ↦ z * sqrt k) hd]
  unfold swError
  calc
    _ ≤ (5 * exp (d * sqrt k) * M) * exp (-(2*d) * sqrt k) :=
      mul_le_mul hu hex (exp_pos _).le (by positivity)
    _ = 5 * M * exp (-d * sqrt k) := by
      calc
        _ = 5 * M * (exp (d * sqrt k) * exp (-(2*d) * sqrt k)) := by ring
        _ = _ := by rw [← exp_add, show d * sqrt k + -(2*d) * sqrt k = -d * sqrt k by ring]

/-- An exponentially growing range of consecutive dyadic height bins contains
at least k+4 primes in every bin. The count is for the half-open bin `(j M, (j+1) M]`. -/
theorem eventually_primeCounting_dyadic_bins :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ k : ℕ in atTop, ∀ j : ℕ, 1 ≤ j →
      (j : ℝ) ≤ 4 * exp (d * sqrt k) →
      k + 4 ≤ ((j + 1) * 2 ^ k).primeCounting - (j * 2 ^ k).primeCounting := by
  obtain ⟨C, c, hC, hc, hc1, hSW⟩ := exists_eventually_primeCounting_sw
  obtain ⟨X₀, hSW⟩ := eventually_atTop.mp hSW
  let d := c * sqrt (log 2) / 2
  have hlog2 : 0 < log 2 := log_pos (by norm_num)
  have hlog2' : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))]
  have hd : 0 < d := by dsimp [d]; positivity
  have hd1 : d ≤ 1 := by
    have hs : sqrt (log 2) ≤ 1 := (sqrt_le_left (by norm_num)).2 (by simpa using hlog2')
    have hh := mul_le_mul hc1 hs (sqrt_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
    dsimp [d]
    linarith
  have hd' : c * sqrt (log 2) = 2*d := by dsimp [d]; ring
  have hdecay : Tendsto (fun k : ℕ ↦ (k:ℝ)*exp (-d*sqrt k)) atTop (𝓝 0) := by
    refine ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 d hd).comp
      (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).congr ?_
    intro k
    dsimp only [Function.comp_apply]
    rw [show (2:ℝ)=(2:ℕ) by norm_num,rpow_natCast,sq_sqrt (by positivity)]
  have hsmall : ∀ᶠ k : ℕ in atTop, 10*C*((k:ℝ)*exp (-d*sqrt k)) < 1/6 := by
    have hh := (hdecay.const_mul (10*C))
    rw [mul_zero] at hh
    exact hh.eventually (gt_mem_nhds (by norm_num))
  have hgrowth : ∀ᶠ k : ℕ in atTop, 12*((k:ℝ)^2/2^k) < 1 := by
    have hh := (tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : (1:ℝ)<2)).const_mul 12
    rw [mul_zero] at hh
    exact hh.eventually (gt_mem_nhds (by norm_num))
  refine ⟨d,hd,?_⟩
  filter_upwards [eventually_ge_atTop (8:ℕ), hsmall, hgrowth,
    (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℕ)<2 by decide)).eventually_ge_atTop X₀]
    with k hk hs hg hX
  intro j hj hj'
  let M : ℕ := 2^k
  let a := j*M
  let b := (j+1)*M
  have hk8 : (8:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0:ℝ) < k := by linarith
  have hM : (0:ℝ) < M := by dsimp [M]; positivity
  have hM2 : 2 ≤ M := by
    dsimp [M]
    exact le_self_pow₀ (by decide) (by omega)
  have haM : M ≤ a := by dsimp [a]; simpa using Nat.mul_le_mul_right M hj
  have hab : a ≤ b := by dsimp [a,b]; gcongr; omega
  have habR : (a:ℝ) ≤ b := by exact_mod_cast hab
  have ha2 : (2:ℝ) ≤ a := by exact_mod_cast (hM2.trans haM)
  have hcastM : (M:ℝ) = 2^k := by simp [M]
  have hw : (b:ℝ) - a = M := by push_cast [a,b]; ring
  have hupper : (b:ℝ) ≤ 5*exp (d*sqrt k)*(M:ℝ) := by
    have hex1 := one_le_exp (show 0 ≤ d*sqrt k by positivity)
    change (((j+1)*M:ℕ):ℝ) ≤ _
    push_cast
    exact mul_le_mul_of_nonneg_right (by linarith) hM.le
  have hlogLower (y : ℕ) (hy : M ≤ y) : (k:ℝ)*log 2 ≤ log y := by
    rw [← log_pow, ← hcastM]
    exact log_le_log hM (by exact_mod_cast hy)
  have hlogUpper : log (b:ℝ) ≤ 3*(k:ℝ) := by
    have h0 : (0:ℝ) < b := by linarith
    apply (log_le_log h0 hupper).trans
    rw [log_mul (by positivity) hM.ne', log_mul (by norm_num) (exp_pos _).ne',
      log_exp, hcastM, log_pow]
    have hl5 := log_le_sub_one_of_pos (by norm_num : 0 < (5:ℝ))
    have hsk : sqrt (k:ℝ) ≤ k := (sqrt_le_left hk0.le).2 (by nlinarith)
    have hdk : d*sqrt (k:ℝ) ≤ k :=
      (mul_le_mul_of_nonneg_right hd1 (sqrt_nonneg _)).trans (by simpa using hsk)
    linarith [mul_le_mul_of_nonneg_left hlog2' hk0.le]
  have he (y : ℕ) (hy : M ≤ y) (hy' : y ≤ b) :
      |(y.primeCounting:ℝ)-li y| ≤ C*(5*(M:ℝ)*exp (-d*sqrt k)) :=
    (hSW y (hX.trans hy)).trans (mul_le_mul_of_nonneg_left
      (sw_bin_bound hc hM hd' hk0.le (hlogLower y hy)
        ((show (y:ℝ) ≤ b by exact_mod_cast hy').trans hupper)) hC.le)
  have hli := li_sub_lower ha2 habR hlogUpper (by positivity : 0 < 3*(k:ℝ))
  rw [hw] at hli
  have herror : 10*C*(M:ℝ)*exp (-d*sqrt k) ≤ M/(6*(k:ℝ)) := by
    apply (le_div_iff₀ (by positivity : 0 < 6*(k:ℝ))).2
    linear_combination 6*(M:ℝ)*hs.le
  have hlower : (k:ℝ)+4 ≤ M/(6*(k:ℝ)) := by
    apply (le_div_iff₀ (by positivity : 0 < 6*(k:ℝ))).2
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity : 0 < (2:ℝ)^k), ← hcastM, one_mul] at hg
    linarith [mul_le_mul_of_nonneg_right (show (k:ℝ)+4 ≤ 2*k by linarith)
      (by positivity : 0 ≤ 6*(k:ℝ))]
  have hcount : (k:ℝ)+4 ≤ (b.primeCounting:ℝ)-(a.primeCounting:ℝ) := by
    have h₁ := (abs_le.mp (he a haM hab)).2
    have h₂ := (abs_le.mp (he b (haM.trans hab) le_rfl)).1
    have hhalf : (M:ℝ)/(3*(k:ℝ)) = 2*(M/(6*(k:ℝ))) := by field_simp; ring
    rw [hhalf] at hli
    linarith only [h₁,h₂,hli,herror,hlower]
  exact_mod_cast (show ((k+4:ℕ):ℝ) ≤ ((b.primeCounting-a.primeCounting:ℕ):ℝ) by
    rw [Nat.cast_sub (Nat.monotone_primeCounting hab), Nat.cast_add]
    exact hcount)

end RokickiConstant.ErdosPrimeSeries

#print axioms RokickiConstant.ErdosPrimeSeries.eventually_primeCounting_dyadic_bins
