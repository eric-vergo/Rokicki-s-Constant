/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.external.PrimeClassCount

/-! # Changing variables in Siegel–Walfisz after deleting prime divisors of q -/

open Finset Filter Real Erdos696
open scoped Topology
namespace RokickiConstant.PrimeClass

theorem height_lower (q : ℕ) [NeZero q] (n : ℕ) : n ≤ coprimePrime q n - 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hs := coprimePrime_strictMono (NeZero.ne q) (Nat.lt_succ_self n)
    change coprimePrime q n < coprimePrime q (n+1) at hs
    have hp := (prime_coprimePrime (NeZero.ne q) n).pos
    omega

theorem log_top : Tendsto (fun n : ℕ ↦ log n) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem log_power_small (A : ℕ) :
    Tendsto (fun n : ℕ ↦ (log n)^A / n) atTop (𝓝 0) := by
  simpa only [Function.comp_def,Real.rpow_natCast,Real.rpow_one] using
    ((isLittleO_log_rpow_rpow_atTop (A:ℝ) zero_lt_one).tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R:=ℝ)))

theorem log_power_le (A : ℕ) :
    ∀ᶠ n : ℕ in atTop, (log n)^A ≤ n := by
  filter_upwards [(log_power_small A).eventually_le_const zero_lt_one,eventually_gt_atTop 0]
    with n hn hn'
  simpa using (div_le_iff₀ (by positivity : 0 < (n:ℝ))).mp hn

private theorem cutoff_count {n q : ℕ} (hn : 20*(q+1) ≤ n)
    (hl : 1 ≤ log n) (he : log (5*log n) ≤ log n/5) :
    q + 2*n < Nat.primeCounting ⌊4*(n:ℝ)*log n⌋₊ := by
  let x := ⌊4*(n:ℝ)*log n⌋₊
  have hn' : 20*((q:ℝ)+1) ≤ n := by exact_mod_cast hn
  have h₀ : 1 ≤ (n:ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) q]
  have hl' : 0 < log n := by linarith
  have hx : 4*(n:ℝ)*log n < (x:ℝ)+1 := Nat.lt_floor_add_one _
  have hu : (x:ℝ) ≤ 4*n*log n := Nat.floor_le (by positivity)
  have ht : 1 < (x:ℝ) := by nlinarith
  have hlog : log ((x:ℝ)+1) ≤ 6/5*log n := by
    have h := log_le_log (by positivity : 0 < (x:ℝ)+1)
      (show (x:ℝ)+1 ≤ n*(5*log n) by nlinarith)
    rw [log_mul (by positivity) (by positivity)] at h
    linarith
  have hlog' := (log_le_log (by positivity) (le_add_of_nonneg_right zero_le_one)).trans hlog
  by_contra! h
  have hp := (div_le_iff₀ (log_pos ht)).mp (Chebyshev.pi_ge x)
  change x.primeCounting ≤ q+2*n at h
  have hc : (x.primeCounting:ℝ) ≤ q+2*(n:ℝ) := by exact_mod_cast h
  have ha := mul_le_mul hc hlog' (log_pos ht).le (by positivity)
  have hb : (2/3:ℝ) ≤ log 2 := by linarith [Real.log_two_gt_d9]
  linarith only [hp,hx,hlog,ha,hl,mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α:=ℝ) x),
    mul_le_mul_of_nonneg_right hn' hl'.le,mul_le_mul_of_nonneg_right
      (Nat.cast_nonneg (α:=ℝ) q) hl'.le]

theorem height_upper (q : ℕ) [NeZero q] : ∀ᶠ n : ℕ in atTop,
    (coprimePrime q (2*n):ℝ) ≤ 4*n*log n := by
  obtain ⟨j,hj⟩ := exists_forall_coprimePrime_add_eq (NeZero.ne q)
  have ht := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    (log_top.const_mul_atTop (by norm_num : (0:ℝ) < 5))
  filter_upwards [ht.eventually_le_const (by norm_num : (0:ℝ) < 1/25),
    eventually_ge_atTop (20*(q+1)),log_top.eventually_ge_atTop 1] with n he hn hl
  have hl' : 0 < log n := by linarith
  change log (5*log n) / (5*log n) ≤ 1/25 at he
  have hc := cutoff_count hn hl (by linarith [(div_le_iff₀ (by positivity)).mp he])
  have hu : coprimePrime q (2*n) ≤ Nat.nth Nat.Prime (q+2*n) :=
    ((coprimePrime_strictMono (NeZero.ne q)).monotone (Nat.le_add_left _ j)).trans_eq (hj _)
  refine (Nat.cast_le.mpr hu).trans (le_trans (Nat.cast_le.mpr ?_) (Nat.floor_le (by positivity)))
  by_contra! h
  exact hc.not_ge ((Nat.monotone_primeCounting' (Nat.succ_le_of_lt h)).trans_eq
    (Nat.primeCounting'_nth_eq _))

theorem absorb {d : ℝ} (hd : 0 < d) (A C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C * (log n)^A ≤ exp (d * sqrt (log n)) := by
  have ht := (tendsto_exp_mul_div_rpow_atTop (2*A) d hd).comp
    (tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  filter_upwards [ht.eventually_ge_atTop C,eventually_gt_atTop 1] with n h hn
  have hl := log_pos (show 1 < (n:ℝ) by exact_mod_cast hn)
  change C ≤ exp (d*sqrt (log n)) / (sqrt (log n))^(2*A) at h
  rw [Real.rpow_mul (by positivity : 0 ≤ sqrt (log n)) 2 A,Real.rpow_two,
    Real.sq_sqrt hl.le] at h
  exact (le_div_iff₀ (by positivity)).mp h

theorem progressionLaw_proof (q : ℕ) [NeZero q] : progressionLaw q := by
  intro A hA
  obtain ⟨C,c,hC,hc,_,hs⟩ := exists_eventually_piMod_sw_nat A hA
  have hx : Tendsto (fun n ↦ coprimePrime q n - 1) atTop atTop :=
    tendsto_atTop_mono (f := id) (height_lower q) tendsto_id
  refine ⟨C,c/2,hC,by positivity,?_⟩
  filter_upwards [hx.eventually hs,height_upper q,eventually_gt_atTop 1,
    absorb (half_pos hc) 1 4] with n he hu hn ha m hm hq hM a hcop
  let x := coprimePrime q n - 1
  have hl := log_pos (show 1 < (n:ℝ) by exact_mod_cast hn)
  have hn' : (n:ℝ) ≤ x := Nat.cast_le.mpr (height_lower q n)
  have hlog := log_le_log (by positivity) hn'
  rw [count_eq hq hcop,main]
  refine (he m hm (hM.trans (Real.rpow_le_rpow hl.le hlog hA.le)) a hcop).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  have hxu : (x:ℝ) ≤ 4*n*log n := (Nat.cast_le.mpr <| le_trans (Nat.sub_le _ 1)
    ((coprimePrime_strictMono (NeZero.ne q)).monotone (by omega : n ≤ 2*n))).trans hu
  rw [Real.rpow_one] at ha
  calc
    swError c x ≤ ((n:ℝ) * exp (c/2 * sqrt (log n))) * exp (-c * sqrt (log n)) := by
      apply mul_le_mul _ (exp_monotone (mul_le_mul_of_nonpos_left (sqrt_le_sqrt hlog)
        (neg_nonpos.mpr hc.le))) (by positivity) (by positivity)
      exact hxu.trans (by linarith only [mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α := ℝ) n)])
    _ = swError (c/2) n := by
      rw [swError,mul_assoc,← exp_add]
      congr 2
      ring

end RokickiConstant.PrimeClass
#print axioms RokickiConstant.PrimeClass.progressionLaw_proof
