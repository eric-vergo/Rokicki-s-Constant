/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapPairAdditive
import research.GapPairGrowingTargets

/-! # Polynomial entropy deficiency, simultaneously in the word length -/

open Filter Finset Real Topology
namespace RokickiConstant.GapCarry

theorem pair_constant_bound {k : ℕ} (hk : 0 < k) {B : ℝ} (hB : 1 ≤ B) :
    log (pairConstant B k) + 8*((pairDegree k:ℝ)+1)*log 2 ≤
      (100000+42*B)*(k:ℝ)^6 := by
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hb := zero_lt_one.trans_le hB
  have hv : ((2*k:ℕ):ℝ)+1 ≤ 3*k := by push_cast; linarith only [hk']
  have hd : (pairDegree k:ℝ) ≤ 7*(k:ℝ)^2 := by
    unfold pairDegree
    push_cast
    nlinarith only [hk',mul_le_mul_of_nonneg_right hk' (Nat.cast_nonneg k : (0:ℝ) ≤ k)]
  have hw : log (2*(B*(((2*k:ℕ):ℝ)+1))) ≤ 6*B*k := by
    refine (log_le_sub_one_of_pos (by positivity)).trans ?_
    linarith only [mul_le_mul_of_nonneg_left hv hb.le]
  have hu : (pairDegree k:ℝ)*log (2*(B*(((2*k:ℕ):ℝ)+1))) ≤ 42*B*(k:ℝ)^6 := by
    refine (mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg _)).trans
      ((mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ 6*B*k)).trans ?_)
    linarith only [mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hk' (show 3 ≤ (6:ℕ) by decide)) hb.le]
  have hs : 8*((pairDegree k:ℝ)+1)*log 2 ≤ 64*(k:ℝ)^6 := by
    have ht : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
    linarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ (pairDegree k:ℝ)+1 by positivity),
      hd,one_le_pow₀ hk' (n := 2),pow_le_pow_right₀ hk' (show 2 ≤ (6:ℕ) by decide)]
  unfold pairConstant
  rw [log_mul (by positivity) (by positivity),log_mul (by norm_num) (by positivity),
    log_exp,log_pow]
  linarith only [hs,hu,log_le_sub_one_of_pos (show (0:ℝ)<6 by norm_num),
    pow_le_pow_left₀ (by positivity) hv 6,one_le_pow₀ hk' (n := 6)]

theorem shell_length_bound :
    ∀ᶠ N : ℕ in atTop, 4*log (log N)^2 ≤ N := by
  have h : Tendsto (fun N : ℕ ↦ log N^2 / N) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      ((isLittleO_log_rpow_rpow_atTop ((2:ℕ):ℝ) (by norm_num : (0:ℝ) < 1)).tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hl := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h.eventually_le_const (by norm_num : (0:ℝ)<1/4),hl.eventually_ge_atTop 1,
    eventually_gt_atTop 1] with N hN hx hn
  change 1 ≤ log N at hx
  have hs := (log_le_sub_one_of_pos (zero_lt_one.trans_le hx)).trans (sub_le_self _ zero_le_one)
  linarith only [(div_le_iff₀ (show 0 < (N:ℝ) by positivity)).mp hN,
    pow_le_pow_left₀ (log_nonneg hx) hs 2]

theorem pairUniformLoss_proof : pairUniformLoss := by
  obtain ⟨B,hB,h⟩ := uniform_pair_sets
  have hb := zero_lt_one.trans_le hB
  refine ⟨100000+42*B,by positivity,?_⟩
  filter_upwards [h,shell_length_bound,eventually_gt_atTop 1] with N hN hs hn k hk hx
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hv : ((2*k:ℕ):ℝ)+1 ≤ 3*log (log N) := by push_cast; linarith
  have ht : 4*k ≤ N := by
    have hu : 4*(k:ℝ) ≤ N := by nlinarith
    exact_mod_cast hu
  have hl := pair_cost_lower (by unfold pairConstant; positivity : 0 < pairConstant B k)
    hn ht (hN k (by omega) hv)
  exact (sub_le_sub_left (pair_constant_bound hk hB) _).trans hl

end RokickiConstant.GapCarry
