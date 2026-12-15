/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PrimeTripleUniform
import research.PrimeTripleLoss
import research.PrimeTripleCount
import research.GapIntensity
import research.GapSmallTailTargets

/-! # Uniform integrability of the future prime counts on each shell -/

open Finset Filter Real Topology
namespace RokickiConstant.PrimeTupleSelberg
open PNT GapCarry

private theorem prime_at_triple :
    ∀ᶠ N : ℕ in atTop, (allPrime (3*N) : ℝ) ≤ 6*N*log N := by
  have ht : Tendsto (fun n : ℕ ↦ 3*n) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun n ↦ by simp only [id_eq]; omega) tendsto_id
  have hr : Tendsto (fun n : ℕ ↦ ((3*n : ℕ) : ℝ) / n) atTop (𝓝 3) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    push_cast
    field_simp
  have h := scale_transport prime_scale ht (by norm_num) hr
  filter_upwards [h.eventually_le_const (by norm_num : (3:ℝ)<6),
    eventually_gt_atTop 1] with n hn hn'
  have hx := log_pos (show 1 < (n:ℝ) by exact_mod_cast hn')
  simpa only [mul_assoc] using (div_le_iff₀ (by positivity)).mp hn

theorem factorialMomentLaw_proof : factorialMomentLaw := by
  obtain ⟨C,hC,htr⟩ := uniformTripleLaw_proof
  obtain ⟨A,hA,havg⟩ := tripleLossLaw_proof
  refine ⟨12*C*A, by positivity, ?_⟩
  have hm : StrictMono allPrime := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have ht : Tendsto (fun n : ℕ ↦ allPrime (3*n)) atTop atTop :=
    hm.tendsto_atTop.comp (tendsto_atTop_mono (f := id) (fun n ↦ by simp only [id_eq]; omega)
      tendsto_id)
  filter_upwards [ht.eventually htr, prime_at_triple, eventually_gt_atTop 1] with
    N hp hX hn L hL a ha
  let X := allPrime (3*N)
  let H := ⌊a⌋₊
  have hx := log_pos (show 1 < (N:ℝ) by exact_mod_cast hn)
  have hle : log N ≤ log X := log_le_log (by positivity)
    (Nat.cast_le.mpr ((show N ≤ 3*N by omega).trans (hm.id_le _)))
  have hH : (H:ℝ) ≤ a := Nat.floor_le ha
  let U := ∑ h ∈ Ioc 0 H, ∑ k ∈ Ioc h H,
    (primeCount (fun p ↦ (p+h).Prime ∧ (p+k).Prime) X : ℝ)
  have hg : U * log N ^ 3 ≤ C * (6*N*log N) * (A * a ^ 2) := by
    calc
      _ ≤ U * log X ^ 3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le hle _) (by unfold U; positivity)
      _ ≤ C * X * ∑ h ∈ Ioc 0 H, ∑ k ∈ Ioc h H,
          tripleLoss h * tripleLoss k * tripleLoss (k-h) := by
        unfold U
        simp only [sum_mul, mul_sum]
        exact sum_le_sum fun h hh ↦ sum_le_sum fun k hk ↦ hp h k (mem_Ioc.mp hh).1 (mem_Ioc.mp hk).1
      _ ≤ C * X * (A * a ^ 2) := mul_le_mul_of_nonneg_left ((havg H).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hH 2) hA.le))
          (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hX hC.le) (by positivity)
  have hu : U ≤ 6*C*A*N*(a / log N)^2 := by
    apply le_of_mul_le_mul_right _ (show 0 < log N ^ 3 by positivity)
    exact hg.trans_eq (by field_simp)
  refine (future_factorial_sum hL a).trans ?_
  change 2*U ≤ _
  linarith only [hu]

theorem countMomentLaw_proof : countMomentLaw := by
  obtain ⟨C,hC,hf⟩ := factorialMomentLaw_proof
  refine ⟨1+2*C, by positivity, ?_⟩
  filter_upwards [hf, eventually_gt_atTop 1] with N hN hn L hL a ha
  have hx := log_pos (show 1 < (N:ℝ) by exact_mod_cast hn)
  have hm := hN L hL (log N) hx.le
  rw [div_self hx.ne', one_pow, mul_one] at hm
  have h (n : ℕ) : (futureCount n a : ℝ)^2 ≤
      1 + 2 * ((futureCount n (log N) : ℝ) * (futureCount n (log N) - 1 : ℝ)) := by
    have hs : futureCount n a ≤ futureCount n (log N) :=
      card_le_card (filter_subset_filter _ (Icc_subset_Icc_right (Nat.floor_mono ha)))
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hs) _).trans ?_
    nlinarith [sq_nonneg ((futureCount n (log N) : ℝ) - 1)]
  refine (sum_le_sum fun i _ ↦ h (i+L)).trans ?_
  rw [sum_add_distrib, sum_const, Nat.card_Ico, show 2*N-N=N by omega,
    nsmul_eq_mul, mul_one, ← mul_sum]
  linarith only [hm]

theorem countMassLaw_proof : countMassLaw := by
  obtain ⟨C,hC,hm⟩ := countMomentLaw_proof
  refine ⟨C,hC,?_⟩
  filter_upwards [hm, eventually_gt_atTop 1] with N hN hn b L k hL
  have hx := log_pos (show 1 < (N:ℝ) by exact_mod_cast hn)
  have hc : intensityScale k * log N ≤ log N :=
    mul_le_of_le_one_left hx.le (sub_le_self _ (by positivity))
  have hw : ∑ i ∈ Ico N (2*N), intensityWeight b i L k (log N) ^ 2 ≤
      weightMass b N L k (log N) := by
    exact sum_le_sum fun i _ ↦ pow_le_of_le_one (intensityWeight_nonneg _ _ _ _ _)
      (intensityWeight_le_one _ _ _ _ hx) (by decide)
  rw [mul_comm (C*N)]
  unfold weightedCount
  refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  exact mul_le_mul hw (hN L hL _ hc) (by positivity)
    (le_trans (sum_nonneg fun _ _ ↦ sq_nonneg _) hw)

end RokickiConstant.PrimeTupleSelberg
