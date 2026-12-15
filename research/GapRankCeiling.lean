/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapRankCeilingTargets
import research.GapRankScale

/-! # The opposite orders of the even signature alphabet -/

open Filter Finset Real
namespace RokickiConstant.GapCarry

private theorem past_half {i L : ℕ} (hi : L+1 < i) :
    pastLabel (L+1) i % 2 = 0 ∧ pastLabel (L+1) i / 2 ≤ 2^L-1 := by
  let n := i-(L+1)
  have hh : pastLabel (L+1) i = blockNumerator n (L+1) % 2^(L+1) := rfl
  rw [hh]
  have hd : 2 ∣ 2^(L+1) := dvd_pow_self _ (Nat.succ_ne_zero L)
  constructor
  · rw [Nat.mod_mod_of_dvd _ hd,blockNumerator]
    have := twice_floor_tail (by omega : 1 ≤ n+L)
    omega
  · have hm := Nat.mod_lt (blockNumerator n (L+1)) (by positivity : 0 < 2^(L+1))
    rw [pow_succ] at hm ⊢
    omega

theorem rankCeiling_proof : rankCeiling := by
  rintro N (_|L) t hL hn
  · omega
  let f (i : ℕ) := pastLabel (L+1) i / 2
  let g (i : ℕ) := 2^L-1-f i
  let I := Ico N (2*N)
  have ha (i : ℕ) (hi : i ∈ I) : f i ≤ 2^L-1 :=
    (past_half (hn.trans_le (mem_Ico.mp hi).1)).2
  have hf : signatureCode N (L+1) t f := by
    intro i hi j hj _ he
    have hu := (past_half (hn.trans_le (mem_Ico.mp hi).1)).1
    have hv := (past_half (hn.trans_le (mem_Ico.mp hj).1)).1
    unfold f at he
    omega
  have hg : signatureCode N (L+1) t g := by
    intro i hi j hj hp he
    have hu := ha i hi
    have hv := ha j hj
    apply hf i hi j hj hp
    unfold g at he
    omega
  have hx : (∑ i ∈ I, f i) + (∑ i ∈ I, g i) = N*(2^L-1) := by
    rw [← sum_add_distrib]
    have hb (i : ℕ) (hi : i ∈ I) : f i + g i = 2^L-1 := Nat.add_sub_of_le (ha i hi)
    rw [sum_congr rfl hb,sum_const,smul_eq_mul,show I.card=N by unfold I; rw [Nat.card_Ico]; omega]
  simp only [Nat.add_sub_cancel]
  rcases le_total (∑ i ∈ I, f i) (∑ i ∈ I, g i) with h|h
  · exact ⟨f,hf,by rw [← hx]; unfold I at *; omega⟩
  · exact ⟨g,hg,by rw [← hx]; unfold I at *; omega⟩

theorem shortRankUpper_proof : shortRankUpper := by
  filter_upwards [rankDepth_bound,eventually_gt_atTop 1] with N hd hn
  have hl : 0 < rankDepth N := Nat.succ_pos _
  obtain ⟨f,hf,hs⟩ := rankCeiling_proof N (rankDepth N) (rankPeriod N) hl (by omega)
  refine ⟨f,hf,?_⟩
  let k := Nat.log 2 N
  have hk : 0 < k := Nat.log_pos_iff.mpr ⟨hn,by decide⟩
  have hm : 2^(rankDepth N-1)-1 ≤ 2*k := by
    change 2^(Nat.log 2 k + 1)-1 ≤ _
    rw [pow_succ]
    have := Nat.pow_log_le_self 2 hk.ne'
    omega
  have hu : (∑ i ∈ Ico N (2*N), f i) ≤ N*k := by
    have hv := hs.trans (Nat.mul_le_mul_left N hm)
    rw [mul_left_comm] at hv
    omega
  have hp : (2:ℝ)^k ≤ N := by exact_mod_cast Nat.pow_log_le_self 2 (show N ≠ 0 by omega)
  have hx := log_le_log (by positivity) hp
  rw [log_pow] at hx
  rw [← Nat.cast_sum]
  refine (Nat.cast_le.mpr hu).trans ?_
  rw [Nat.cast_mul,le_div_iff₀ (log_pos (by norm_num)),mul_assoc]
  exact mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg N)

end RokickiConstant.GapCarry
