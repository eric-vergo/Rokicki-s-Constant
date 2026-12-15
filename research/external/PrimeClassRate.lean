/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.external.PrimeClassCount
import research.GapPrimeScale

/-! # Changing variables in Siegel–Walfisz after deleting prime divisors of q -/

open Finset Filter Real Erdos696
open scoped Topology
namespace RokickiConstant.PrimeClass
open GapCarry

variable (q : ℕ) [NeZero q]

theorem height_lower (n : ℕ) : n ≤ coprimePrime q n - 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hs := coprimePrime_strictMono (NeZero.ne q) (Nat.lt_succ_self n)
    change coprimePrime q n < coprimePrime q (n+1) at hs
    have hp := (prime_coprimePrime (NeZero.ne q) n).pos
    omega

theorem height_upper : ∀ᶠ n : ℕ in atTop,
    (coprimePrime q (2*n):ℝ) ≤ 4*n*log n := by
  obtain ⟨j,hj⟩ := exists_forall_coprimePrime_add_eq (NeZero.ne q)
  have ht : Tendsto (fun n : ℕ ↦ 3*n) atTop atTop :=
    tendsto_atTop_mono (f := id) (by intro n; dsimp; omega) tendsto_id
  have h := scale_transport prime_scale ht (by norm_num : (0:ℝ) < 3) (by
    refine (tendsto_const_nhds (x := (3:ℝ))).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    push_cast
    field_simp)
  filter_upwards [h.eventually_le_const (by norm_num : (3:ℝ) < 4),
    eventually_ge_atTop q,eventually_gt_atTop 1] with n he hn hn'
  have hl := log_pos (show 1 < (n:ℝ) by exact_mod_cast hn')
  have hu := (coprimePrime_strictMono (NeZero.ne q)).monotone
    (show 2*n ≤ j+(3*n-q) by omega)
  rw [hj,Nat.add_sub_of_le (by omega : q ≤ 3*n)] at hu
  rw [mul_assoc]
  exact (Nat.cast_le.mpr hu).trans ((div_le_iff₀ (by positivity)).mp he)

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

theorem progressionLaw_proof : progressionLaw q := by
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
