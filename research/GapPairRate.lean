/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapPairLower
import research.GapPairRetained

/-! # Entropy of the actual two-gap observations -/

open Filter Finset Real Topology
namespace RokickiConstant.GapCarry

theorem pairEntropySaving_proof : pairEntropySaving := by
  obtain ⟨δ,hδ,h⟩ := pair_rank_gain
  refine ⟨δ/(3/2),by positivity,?_⟩
  have hl := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h,eventually_gt_atTop 1,hl.eventually_ge_atTop 1] with N hN hn hx k
  change 1 ≤ log N at hx
  obtain ⟨f,hf,hc⟩ := hN
  have hu := pairCode (I := Ico N (2*N-2*k)) (k := k) (Subset.rfl) hn hf hc
    (by positivity : 0 < (N:ℝ)) (Nat.cast_le.mpr (by rw [Nat.card_Ico]; omega)) le_rfl hx
  have hp := zero_lt_one.trans_le hx
  rw [log_div (by positivity) (by positivity),log_mul (by positivity) hp.ne',
    log_mul (by positivity) (by positivity)] at hu
  rw [log_div (by norm_num : (3:ℝ) ≠ 0) (by norm_num)]
  linarith only [hu]

theorem pairRateLaw_proof : pairRateLaw := by
  intro k hk
  obtain ⟨η,_,hu⟩ := pairEntropySaving_proof
  have hcost : Tendsto (fun N : ℕ ↦ sampleCost (Ico N (2*N-2*k)) (pairWord k) /
      (N*log (log N))) atTop (𝓝 (k:ℝ)) := by
    refine tendsto_order.mpr ⟨?_,?_⟩
    · intro b hb
      filter_upwards [pair_word_lower hb hk,loglog_atTop.eventually_gt_atTop 0,
        eventually_gt_atTop 0] with N hN hl hn
      exact (lt_div_iff₀ (by positivity)).mpr hN
    intro b hb
    have hd := sub_pos.mpr hb
    filter_upwards [hu,loglog_atTop.eventually_gt_atTop 0,eventually_gt_atTop 0,
      loglog_atTop.eventually_gt_atTop (k*(1+log (3/2)-η)/(b-k))] with N hN hl hn ht
    refine (div_lt_iff₀ (by positivity)).mpr ((hN k).trans_lt ?_)
    linarith only [mul_lt_mul_of_pos_left ((div_lt_iff₀ hd).mp ht) (show 0 < (N:ℝ) by positivity)]
  have hv : Tendsto (fun N : ℕ ↦ (↑(N-2*k):ℝ)/N) atTop (𝓝 1) := by
    have ht := (tendsto_const_nhds (x := (↑(2*k):ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ))
    have hm := ht.const_sub 1
    rw [sub_zero] at hm
    refine hm.congr' ?_
    filter_upwards [eventually_ge_atTop (2*k),eventually_gt_atTop 0] with N he hn
    rw [Nat.cast_sub he,sub_div,div_self (by positivity)]
  have H := hcost.div hv one_ne_zero
  rw [div_one] at H
  refine H.congr' ?_
  filter_upwards [eventually_gt_atTop (2*k),loglog_atTop.eventually_gt_atTop 0] with N hn hl
  have : 0 < N := by omega
  have : 0 < N-2*k := by omega
  simp only [Pi.div_apply,pairEntropy]
  field_simp

end RokickiConstant.GapCarry
