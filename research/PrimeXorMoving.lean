/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.PrimeXorBridgeTargets
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! # Moving averages over a growing number of unit shifts -/

open Real Finset Filter Topology
namespace RokickiConstant.PrimeXor
open DampedRace GapWords

noncomputable def avg (f : ℕ → ℝ) (M m : ℕ) : ℝ := (∑ i ∈ range M, f (m+i)) / M

theorem avg_zero (f : ℕ → ℝ) (M : ℕ) : avg f M 0 = (∑ i ∈ range M, f i) / M := by
  simp [avg]

private theorem avg_comm (f : ℕ → ℝ) (M K m : ℕ) :
    avg (avg f K) M m = avg (avg f M) K m := by
  simp only [avg,← sum_div,div_div]
  rw [sum_comm, mul_comm]
  congr 1
  exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by rw [show m+j+i=m+i+j by omega]

private theorem sum_bound (f : ℕ → ℝ) (hf : ∀ m, |f m| ≤ 1) (M m : ℕ) :
    |∑ i ∈ range M, f (m+i)| ≤ M :=
  (abs_sum_le_sum_abs _ _).trans (by simpa using sum_le_sum fun i (_ : i ∈ range M) ↦ hf (m+i))

theorem avg_bound {f : ℕ → ℝ} (hf : ∀ m, |f m| ≤ 1) (M m : ℕ) :
    |avg f M m| ≤ 1 := by
  rw [avg,abs_div,Nat.abs_cast]
  exact (div_le_div_of_nonneg_right (sum_bound f hf M m) (by positivity)).trans
    (div_self_le_one _)

private theorem avg_shift {f : ℕ → ℝ} (hf : ∀ m, |f m| ≤ 1) (M m j : ℕ) :
    |avg f M (m+j) - avg f M m| ≤ 2*j/M := by
  let g i := f (m+i)
  have e := (sum_range_add g j M).symm.trans
    (by rw [Nat.add_comm j M,sum_range_add g M j])
  unfold g at e
  simp only [← add_assoc] at e
  rw [avg,avg,← sub_div,abs_div,Nat.abs_cast]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [show (∑ i ∈ range M, f (m+j+i)) - ∑ i ∈ range M, f (m+i) =
    (∑ i ∈ range j, f (m+M+i)) - ∑ i ∈ range j, f (m+i) by linarith]
  exact (abs_sub _ _).trans ((add_le_add (sum_bound f hf j _) (sum_bound f hf j _)).trans_eq
    (two_mul _).symm)

theorem avg_close {f : ℕ → ℝ} (hf : ∀ m, |f m| ≤ 1) {K : ℕ} (hk : 0 < K) (M m : ℕ) :
    |avg (avg f K) M m - avg f M m| ≤ 2*K/M := by
  rw [avg_comm]
  change |(∑ i ∈ range K, avg f M (m+i)) / K - avg f M m| ≤ _
  have e : (∑ _i ∈ range K, avg f M m) / K = avg f M m := by
    rw [sum_const,card_range,nsmul_eq_mul]
    field_simp
  conv_lhs => arg 1; rhs; rw [← e]
  rw [← sub_div,← sum_sub_distrib,abs_div,Nat.abs_cast,div_le_iff₀ (by positivity)]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hs (i) (hi : i ∈ range K) : |avg f M (m+i) - avg f M m| ≤ 2*K/M := by
    refine (avg_shift hf M m i).trans ?_
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (mem_range.mp hi).le) (by norm_num)) (by positivity)
  exact (sum_le_sum hs).trans_eq (by rw [sum_const,card_range,nsmul_eq_mul,mul_comm])

theorem avg_sq_le (f : ℕ → ℝ) (M m : ℕ) :
    avg f M m ^ 2 ≤ avg (fun i ↦ f i ^ 2) M m := by
  by_cases hm : M = 0
  · simp [hm,avg]
  rw [avg,avg,div_pow,div_le_div_iff₀ (by positivity) (by positivity)]
  have h := sq_sum_le_card_mul_sum_sq (s := range M) (f := fun i ↦ f (m+i))
  rw [card_range] at h
  exact (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg M)).trans_eq (by ring)

private theorem moving_le {f : ℕ → ℝ} (hf : ∀ m, |f m| ≤ 1)
    {M N K : ℕ} (hm : 0 < M) (hn : 0 < N) (hk : 0 < K) :
    avg (fun m ↦ avg f M m ^ 2) N 0 ≤
      avg (fun m ↦ avg f K m ^ 2) N 0 + 2*M/N + 4*K/M := by
  let g m := avg f K m ^ 2
  have hg (m) : |g m| ≤ 1 := by
    rw [show g m = _ from rfl, abs_of_nonneg (sq_nonneg _)]
    exact (sq_le_sq.mpr ((avg_bound hf K m).trans_eq abs_one.symm)).trans_eq (one_pow _)
  have e (m : ℕ) : avg f M m ^ 2 ≤ avg g M m + 4*K/M := by
    have hx := avg_close hf hk M m
    have hy : |avg (avg f K) M m + avg f M m| ≤ 2 :=
      (abs_add_le _ _).trans (by linarith [avg_bound (avg_bound hf K) M m,avg_bound hf M m])
    have hs := mul_le_mul hx hy (abs_nonneg _) (by positivity)
    rw [← abs_mul, mul_comm (_-_) (_+_), ← sq_sub_sq] at hs
    have ht : avg (avg f K) M m ^ 2 ≤ avg g M m := avg_sq_le (avg f K) M m
    rw [show 2*(K:ℝ)/M*2=4*K/M by ring] at hs
    linarith [(abs_le.mp hs).1]
  have h₁ := (abs_le.mp (avg_close hg hm N 0)).2
  refine le_trans ?_ (add_le_add_left (show avg (avg g M) N 0 ≤ avg g N 0 + 2*M/N
    by linarith) _)
  rw [avg_zero,avg_zero]
  refine (div_le_div_of_nonneg_right (sum_le_sum fun m _ ↦ e m) (by positivity)).trans_eq ?_
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,add_div]
  congr 1
  field_simp

theorem depth_pos (N : ℕ) : 0 < depth N := Nat.succ_pos _

theorem depth_ratio : Tendsto (fun N : ℕ ↦ (depth N:ℝ) / N) atTop (𝓝 0) := by
  have hlog := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hu := (hlog.div_const (log 2)).add (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ))
  simp only [zero_div,zero_add,Function.comp_apply,id_eq] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards with N
  have hh := natLog_le_logb N 2
  rw [logb,Nat.cast_ofNat] at hh
  simp only [depth,Nat.cast_add,Nat.cast_one,add_div]
  refine add_le_add (le_trans (div_le_div_of_nonneg_right hh (by positivity)) ?_) le_rfl
  exact le_of_eq (by ring)

theorem movingSquareLaw_proof : movingSquareLaw := by
  intro h J hj k
  let f i := marked J i * marked J (i+(k+1))
  have hf (i) : |f i| ≤ 1 := by simp [f,abs_mul,abs_marked]
  have he (M m) : DampedRace.score J 1 M m k = avg f M m := by
    simp only [DampedRace.score,one_mul,avg,f]
    exact congrArg (· / (M:ℝ)) (sum_congr rfl fun i _ ↦ by
      rw [show m+(k+1)+i=m+i+(k+1) by omega])
  simp only [he]
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hp : 0 < ε/4 := by positivity
  obtain ⟨K,hK,hK'⟩ := ((eventually_gt_atTop 0).and
    ((tendsto_const_div_atTop_nhds_zero_nat 1).eventually (gt_mem_nhds hp))).exists
  have ht := score_limit (normal_digits.mp h) hj (by decide : 0 < 1) hK k
  simp only [he] at ht
  have hm := depth_ratio.const_mul 2
  rw [mul_zero] at hm
  have hr := (tendsto_const_div_atTop_nhds_zero_nat (4*K:ℝ)).comp log_steps
  filter_upwards [eventually_gt_atTop 0,ht.eventually (gt_mem_nhds
    (show 1/(K:ℝ) < ε/2 by linarith)),hm.eventually (gt_mem_nhds hp),
    hr.eventually (gt_mem_nhds hp)] with N hn ha hb hc
  have hw := moving_le hf (depth_pos N) hn hK
  rw [avg_zero,avg_zero] at hw
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  change 4*(K:ℝ) / (depth N:ℝ) < ε/4 at hc
  rw [← mul_div_assoc] at hb
  linarith

end RokickiConstant.PrimeXor

#print axioms RokickiConstant.PrimeXor.movingSquareLaw_proof
