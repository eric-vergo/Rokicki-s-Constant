/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapWordInformation
import research.GapEntropy

/-! # Entropy of every fixed length of consecutive integer prime tails -/

open Filter Finset Real Topology
namespace RokickiConstant.GapCarry
open ErdosTailOrbit

private theorem cost_extend (Y : ℕ → ℕ) {k N : ℕ} (hk : k ≤ N) (hn : 0 < N) :
    sampleCost (Ico N (2*N+k)) Y ≤ N*shellEntropy N Y + (2*(k:ℝ)+1)*N := by
  let I := Ico N (2*N)
  let J := Ico N (2*N+k)
  have hi : I ⊆ J := Ico_subset_Ico le_rfl (Nat.le_add_right _ _)
  have hI : I.card = N := by rw [Nat.card_Ico]; omega
  have hj : (J.card:ℝ) ≤ 2*N := by
    exact_mod_cast (show J.card ≤ 2*N by rw [Nat.card_Ico]; omega)
  let g (i : ℕ) := log ((N:ℝ)/shellFrequency N Y (Y i))
  let f (i : ℕ) := log ((J.card:ℝ)/(J.filter fun j ↦ Y j = Y i).card)
  have h₁ (i : ℕ) (hi' : i ∈ I) : f i ≤ 1+g i := by
    have hu := freq_pos (mem_image_of_mem Y hi')
    have hp : (shellFrequency N Y (Y i):ℝ) ≤ (J.filter fun j ↦ Y j = Y i).card :=
      Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hi))
    have ht : 0 < (J.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨i,hi hi'⟩)
    refine (log_le_log (div_pos ht (hu.trans_le hp))
      ((div_le_div_of_nonneg_left ht.le hu hp).trans (div_le_div_of_nonneg_right hj hu.le))).trans ?_
    rw [mul_div_assoc,log_mul (by norm_num) (by positivity)]
    exact add_le_add (by linarith [log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]) le_rfl
  have h₂ (i : ℕ) (hi' : i ∈ J \ I) : f i ≤ 2*N := by
    have hp : 1 ≤ ((J.filter fun j ↦ Y j = Y i).card:ℝ) := by
      have hc : 0 < (J.filter fun j ↦ Y j = Y i).card :=
        card_pos.mpr ⟨i,mem_filter.mpr ⟨(mem_sdiff.mp hi').1,rfl⟩⟩
      exact_mod_cast (show 1 ≤ (J.filter fun j ↦ Y j = Y i).card from hc)
    have ht : 0 < (J.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨i,(mem_sdiff.mp hi').1⟩)
    refine (log_le_sub_one_of_pos (div_pos ht (zero_lt_one.trans_le hp))).trans ?_
    exact (sub_le_self _ zero_le_one).trans ((div_le_self ht.le hp).trans hj)
  have hs : ∑ i ∈ I, g i = N * shellEntropy N Y := by
    unfold shellEntropy
    rw [mul_div_cancel₀ _ (by positivity),freq_weight N Y (fun j ↦ log ((N:ℝ)/shellFrequency N Y j))]
  change ∑ i ∈ J, f i ≤ _
  rw [← sum_sdiff hi]
  refine (add_le_add (sum_le_sum h₂) (sum_le_sum h₁)).trans_eq ?_
  have hJ : (J \ I).card = k := by rw [card_sdiff_of_subset hi,hI,Nat.card_Ico]; omega
  rw [sum_add_distrib,hs,sum_const,sum_const,hJ,hI,nsmul_eq_mul,nsmul_eq_mul]
  ring

private theorem word_entropy_upper {k : ℕ} {b : ℝ} (hb : (k:ℝ) < b) :
    ∀ᶠ N : ℕ in atTop, sampleCost (Ico N (2*N)) (tailWord k) / (N*log (log N)) < b := by
  let Y (i) := ⌊gapTail i⌋₊
  have hl := integerEntropyLaw_proof
  unfold integerEntropyLaw at hl
  have hc := (tendsto_const_nhds (x := 2*(k:ℝ)+1)).div_atTop loglog_atTop
  have ht := (hl.add hc).const_mul (k:ℝ)
  rw [add_zero,mul_one] at ht
  filter_upwards [ht.eventually_lt_const hb,eventually_ge_atTop k,eventually_gt_atTop 0,
    loglog_atTop.eventually_gt_atTop 0] with N hu hk hn hx
  let g (j : Fin k) (i : ℕ) := i+j.val
  have hp : sampleCost (Ico N (2*N)) (tailWord k) ≤ (k:ℝ)*sampleCost (Ico N (2*N+k)) Y := by
    refine productCostLaw_proof k _ _ _ _ g ?_ ?_ ?_
    · intro j i hi
      obtain ⟨h₁,h₂⟩ := mem_Ico.mp hi
      exact mem_Ico.mpr ⟨by unfold g; omega,by unfold g; omega⟩
    · exact fun _ _ _ _ _ h ↦ Nat.add_right_cancel h
    · exact fun _ _ _ _ h ↦ funext h
  refine lt_of_le_of_lt (div_le_div_of_nonneg_right
    (hp.trans (mul_le_mul_of_nonneg_left (cost_extend Y hk hn) (Nat.cast_nonneg _)))
    (by positivity)) ?_
  change k*(shellEntropy N Y/log (log N) + (2*(k:ℝ)+1)/log (log N)) < b at hu
  convert hu using 1
  field_simp

theorem blockEntropyLaw_proof : blockEntropyLaw := by
  intro k hk
  exact tendsto_order.2 ⟨fun _ hb ↦ word_entropy_lower hk hb,fun _ hb ↦ word_entropy_upper hb⟩

end RokickiConstant.GapCarry
