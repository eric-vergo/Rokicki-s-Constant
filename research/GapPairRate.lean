/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapPairLower
import research.GapPairRanks
import research.GapPhaseCode

/-! # Entropy of the actual two-gap observations -/

open Filter Finset Real Topology
namespace RokickiConstant.GapCarry

theorem pairEntropySaving_proof : pairEntropySaving := by
  obtain ⟨δ,hδ,h⟩ := pair_rank_gain
  refine ⟨δ/(3/2),by positivity,?_⟩
  have hl := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h,eventually_gt_atTop 1,hl.eventually_ge_atTop 1] with N hN hn hx k
  change 1 ≤ log N at hx
  have hx' := zero_lt_one.trans_le hx
  obtain ⟨f,hf,hc⟩ := hN
  let I := Ico N (2*N-2*k)
  let r (i : ℕ) (u : Fin k) := f (halfPair (i+2*u.val))
  let M := (3/2)*log N
  have hM : 0 < M := by unfold M; positivity
  have hd (i) (hi : i ∈ I) (j) (hj : j ∈ I) (_ : i%1=j%1) (he : r i = r j) :
      pairWord k i = pairWord k j := by
    have := (mem_Ico.mp hi).1
    have := (mem_Ico.mp hj).1
    funext u
    unfold pairWord
    rw [← halfPair_exact (by omega), ← halfPair_exact (by omega)]
    exact congrArg (2 * ·) (hf (congrFun he u))
  refine (phase_code_bound _ (by decide : 0 < 1) r hM hd).trans ?_
  rw [Nat.cast_one,log_one,mul_zero,zero_add]
  have ha (u : Fin k) :
      ∑ i ∈ I, (log M + ((r i u:ℝ)+1)/M) ≤
        N*(log (log N)+1+log (3/2)-δ/(3/2)) := by
    have hs : I.image (fun i ↦ i+2*u.val) ⊆ Ico N (2*N) := by
      intro j hj
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      have := mem_Ico.mp hi
      exact mem_Ico.mpr (by omega)
    have hb := (sum_le_sum_of_subset_of_nonneg
      (f := fun i ↦ (f (halfPair i):ℝ)+1) hs (by intros; positivity)).trans hc
    rw [sum_image (by intro i _ j _ he; exact Nat.add_right_cancel he)] at hb
    have hi : (I.card:ℝ) ≤ N := Nat.cast_le.mpr (by unfold I; rw [Nat.card_Ico]; omega)
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_div]
    refine (add_le_add (mul_le_mul_of_nonneg_right hi
      (log_nonneg (show 1 ≤ M by unfold M; linarith))) (div_le_div_of_nonneg_right hb hM.le)).trans ?_
    unfold M
    rw [log_mul (by norm_num) hx'.ne']
    apply le_of_eq
    field_simp
    ring
  refine (sum_le_sum (fun u _ ↦ ha u)).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_assoc]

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
