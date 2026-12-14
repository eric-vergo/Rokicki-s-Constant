/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.TwoAdicPrefixTargets

/-! # Sublinear two-adic precision of the real prime prefixes -/

open Filter Finset Real Topology

namespace RokickiConstant

private theorem lastOneEnd_le {N : ℕ} (hN : 0 < N) : lastOneEnd N ≤ N := by
  unfold lastOneEnd
  exact Nat.succ_le_of_lt ((Nat.findGreatest_le _).trans_lt (by omega))

private theorem lt_lastOneEnd {N j : ℕ} (hj : j < N) (hd : rokickiDigit j ≠ 0) :
    j < lastOneEnd N := by
  have := rokickiDigit_le_one j
  exact Nat.lt_succ_of_le (Nat.le_findGreatest (by omega : j ≤ N - 1) (by omega))

theorem tendsto_lastOneEnd : Tendsto lastOneEnd atTop atTop := by
  refine tendsto_atTop.2 fun n ↦ ?_
  obtain ⟨j, hj, hd⟩ := rokickiDigit_frequently_ne_zero n
  filter_upwards [eventually_gt_atTop j] with N hN
  exact hj.trans (lt_lastOneEnd hN hd).le

/-- Deleting the terminal zeros preserves the numerator of the digit mean. Both
means tend to one half, so the retained fraction tends to one. -/
theorem tendsto_lastOneEnd_div :
    Tendsto (fun N : ℕ ↦ (lastOneEnd N : ℝ) / N) atTop (𝓝 1) := by
  have h := PNT.tendsto_rokickiDigit_mean
  have hlim := h.div (h.comp tendsto_lastOneEnd) (by norm_num)
  rw [div_self (by norm_num : (1 / 2 : ℝ) ≠ 0)] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0, h.eventually (lt_mem_nhds (by norm_num :
    (0 : ℝ) < 1 / 2))] with N hN hpos
  have he : (∑ j ∈ range (lastOneEnd N), (rokickiDigit j : ℝ)) =
      ∑ j ∈ range N, (rokickiDigit j : ℝ) := by
    apply sum_subset (range_mono (lastOneEnd_le hN))
    intro j hj hj'
    have hzero : rokickiDigit j = 0 :=
      by_contra fun hd ↦ hj' (mem_range.mpr (lt_lastOneEnd (mem_range.mp hj) hd))
    simp [hzero]
  simp only [Pi.div_apply, Function.comp_apply, he]
  have hs : (∑ j ∈ range N, (rokickiDigit j : ℝ)) ≠ 0 := by
    intro hz
    simp [hz] at hpos
  have hm : (lastOneEnd N : ℝ) ≠ 0 := by unfold lastOneEnd; positivity
  field_simp

variable {K : Type*} [Field K] (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v)
    (h₂ : v 2 = 1 / 2)

include hv h₂

/-- The unique largest term in the nonarchimedean norm is the final one bit. -/
theorem abs_prefix_eq_lastOneEnd {N : ℕ} (hN : 0 < N) :
    v (oeisA362583 N : K) = (1 / 2 : ℝ) ^ (N - lastOneEnd N) := by
  let k := Nat.findGreatest (fun j ↦ rokickiDigit j = 1) (N - 1)
  have hk : k ≤ N - 1 := Nat.findGreatest_le _
  have hbit : rokickiDigit k = 1 :=
    Nat.findGreatest_spec (P := fun j ↦ rokickiDigit j = 1) (Nat.zero_le _)
      (by simp [rokickiDigit, Nat.nth_prime_one_eq_three])
  let g (j : ℕ) := (rokickiDigit j : K) * 2 ^ (N - 1 - j)
  have he : v (g k) = (1 / 2 : ℝ) ^ (N - lastOneEnd N) := by
    simp [g, hbit, map_pow, h₂, show N - 1 - k = N - lastOneEnd N by
      change N - 1 - k = N - (k + 1); omega]
  rw [← he, oeisA362583, Nat.cast_sum]
  push_cast
  apply hv.apply_sum_eq_of_lt g v.map_neg (mem_range.mpr (by omega : k < N))
  intro j hj hjk
  rw [he]
  by_cases hd : rokickiDigit j = 0
  · simp only [g, hd, Nat.cast_zero, zero_mul, map_zero]
    positivity
  have hbit' : rokickiDigit j = 1 := by have := rokickiDigit_le_one j; omega
  have hlast := lt_lastOneEnd (mem_range.mp hj) hd
  change j < k + 1 at hlast
  have hlt : N - lastOneEnd N < N - 1 - j := by
    change N - (k + 1) < N - 1 - j
    omega
  simp only [g, hbit', Nat.cast_one, one_mul, map_pow, h₂]
  rw [← Real.rpow_natCast, ← Real.rpow_natCast]
  exact rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) (by exact_mod_cast hlt)

/-- A fixed local value cannot cancel the last one bit after clearing denominators. -/
theorem twoAdicPrefixLaw_proof : twoAdicPrefixLaw K v := by
  intro x ε hε
  have hlim := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)).comp tendsto_lastOneEnd).mul_const (v x)
  rw [zero_mul] at hlim
  filter_upwards [eventually_gt_atTop 0, hlim.eventually (gt_mem_nhds zero_lt_one),
    tendsto_lastOneEnd_div.eventually (lt_mem_nhds (by linarith : 1 - ε < 1))]
    with N hN hx hr
  have he := abs_prefix_eq_lastOneEnd v hv h₂ hN
  have hsmall : v (-(2 ^ N * x)) < v (oeisA362583 N : K) := by
    rw [v.map_neg, map_mul, map_pow, h₂, he]
    nth_rw 1 [← Nat.sub_add_cancel (lastOneEnd_le hN)]
    rw [pow_add, mul_assoc]
    exact mul_lt_of_lt_one_right (by positivity) hx
  rw [sub_eq_add_neg, hv.add_eq_left_of_lt v.map_neg hsmall, he, ← Real.rpow_natCast]
  apply rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num)
  rw [Nat.cast_sub (lastOneEnd_le hN)]
  have := (lt_div_iff₀ (by positivity : 0 < (N : ℝ))).mp hr
  linarith

end RokickiConstant

#print axioms RokickiConstant.tendsto_lastOneEnd_div
#print axioms RokickiConstant.abs_prefix_eq_lastOneEnd
#print axioms RokickiConstant.twoAdicPrefixLaw_proof
