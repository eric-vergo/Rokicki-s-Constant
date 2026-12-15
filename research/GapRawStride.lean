/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapRawCost

/-! # Eliminating the phase tag from the critical stride-two moment -/

open Filter Finset Real
namespace RokickiConstant.GapCarry

theorem rawStrideCriterion_proof : rawStrideCriterion := by
  intro h
  by_contra hq
  obtain ⟨t,ht,η,hη,hp⟩ := fixed_phase_rank hq
  let δ := min η 1 / 8
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ ≤ 1/8 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have hη' : 8*δ ≤ η := by unfold δ; linarith only [min_le_left η 1]
  let a := 1/2-δ
  have ha : 0 < a := by unfold a; linarith
  obtain ⟨c,hc,hc'⟩ := exists_between (show exp 1*a < exp 1/2 by
    rw [div_eq_mul_one_div]; exact mul_lt_mul_of_pos_left (by unfold a; linarith) (exp_pos _))
  have hc₀ := (mul_pos (exp_pos 1) ha).trans hc
  have hm := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ exp 1*a/c)
    ((div_lt_one hc₀).mpr hc)
  have hu := (hm.comp (tendsto_add_atTop_nat 1)).const_mul (t:ℝ)
  rw [mul_zero] at hu
  obtain ⟨k,hk,hr⟩ := ((h δ hd c hc₀ hc').and_eventually
    (hu.eventually_le_const (by positivity : 0 < δ^2))).exists
  have hl := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hn := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hd
  obtain ⟨N,⟨L,hL,D,hD,hδ,ht'⟩,hN,hb,hx,hk'⟩ := (hk.and_eventually
    ((hp hq).and ((eventually_gt_atTop (2*k+1)).and
      ((hl.eventually_ge_atTop (1/δ)).and (hn.eventually_ge_atTop (2*(k:ℝ))))))).exists
  change 1/δ ≤ log N at hx
  have hx₀ := (by positivity : 0 < 1/δ).trans_le hx
  let A := ⌊((k:ℝ)+1)*(a*log N-1)⌋₊
  have h₀ : 0 ≤ a*log N-1 := by
    have h₁ := (div_le_iff₀ hd).mp hx
    have h₂ : δ ≤ a := by unfold a; linarith
    linarith only [h₁,mul_le_mul_of_nonneg_right h₂ hx₀.le]
  have hA : (A:ℝ) ≤ ((k:ℝ)+1)*(a*log N-1) := Nat.floor_le (by positivity)
  obtain ⟨f,hf,hcost⟩ := hN L hL
  obtain ⟨I,hi,_,hcst,hs⟩ := phase_word_bound 2 k A (by omega) ht hf
  have hsize : ((I ∩ D).image (signatureWord L 2 k)).card ≤ t * (A+k+1).choose (k+1) := by
    have hv := card_image_le (s := I.image fun i ↦ (i%t,signatureWord L 2 k i)) (f := Prod.snd)
    rw [image_image] at hv
    exact (card_le_card (image_mono _ inter_subset_left)).trans (hv.trans hs)
  have hv := raw_small_support hd hc₀ hA inter_subset_right hsize hr ht'
  have htotal : (I ∪ D).card ≤ N := by
    have : D ⊆ Ico N (2*N) := hD.trans (Ico_subset_Ico le_rfl (Nat.sub_le _ _))
    exact (card_le_card (union_subset hi this)).trans (by rw [Nat.card_Ico]; omega)
  have hw : (I.card:ℝ)+D.card ≤ (N:ℝ)+(I ∩ D).card := by
    exact_mod_cast (card_union_add_card_inter I D).symm.le.trans (Nat.add_le_add_right htotal _)
  have hI : (I.card:ℝ) ≤ 2*δ*N := by linarith only [hv,hδ,hw]
  have hN' : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  refine raw_cost_false hd hd' hN' hx hk' hI (Nat.lt_floor_add_one _).le hcst ?_
  rw [Nat.cast_sum]
  exact hcost.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

end RokickiConstant.GapCarry
