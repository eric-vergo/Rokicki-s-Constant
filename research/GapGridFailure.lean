/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapGridAligned

/-! # Almost every edit at the minimal rate fails each growing dyadic test -/

open Filter Real Finset
namespace RokickiConstant.GapModel.MovingMod

lemma failures_le (x : ℕ → ℕ) (n e : ℕ) : failures x n e ≤ edits x primes n := by
  apply card_le_card
  intro i hi
  obtain ⟨hi,hn⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hi,fun he ↦ hn (he ▸ Nat.ModEq.refl _)⟩

lemma failures_mono (x : ℕ → ℕ) (n : ℕ) : Monotone (failures x n) := by
  intro j k hj
  apply card_le_card
  intro i hi
  obtain ⟨hi,hn⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hi,fun he ↦ hn (he.of_dvd (pow_dvd_pow _ hj))⟩

theorem failureRatioLaw_proof : failureRatioLaw := by
  intro x u hx he r hr hu θ hθ e hE
  let δ := min θ (1/2)
  have hd : 0 < δ := lt_min hθ (by norm_num)
  have hl : δ < 1 := (min_le_right ..).trans_lt (by norm_num)
  have h₂ := log_pos (by norm_num : (1:ℝ)<2)
  refine tendsto_order.2 ⟨fun c hc ↦ ?_,fun c hc ↦ ?_⟩
  · let b := max c 0
    have hb : 0 ≤ b := le_max_right ..
    have hb' : b < 1 := max_lt hc zero_lt_one
    let a := 1-δ + δ*b
    have ha : 0 < a := add_pos_of_pos_of_nonneg (sub_pos.mpr hl) (mul_nonneg hd.le hb)
    have ha' : a < 1 := by unfold a; nlinarith
    obtain ⟨d,hd₀,hd₁⟩ := exists_between
      (show log 2 < log 2/a from (lt_div_iff₀ ha).mpr
        (by simpa using mul_lt_mul_of_pos_left ha' h₂))
    obtain ⟨t,ht,ht'⟩ := exists_between ((lt_div_iff₀ ha).mp hd₁)
    filter_upwards [tradeoffLaw_proof x u hx he r hr δ hd hl t ht',hu d hd₀,hE,
      loglog_grows.eventually_ge_atTop 0,eventually_gt_atTop 0] with n hn hu' hne hy hn₀
    have hsub : depthAt δ n ≤ e n := by
      apply le_trans _ hne
      exact Nat.floor_mono (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (min_le_left ..) hy) h₂.le)
    have hgt : b*edits x primes n < (failures x n (depthAt δ n):ℝ) := by
      by_contra! h
      have hV : (1-δ)*edits x primes n + δ*failures x n (depthAt δ n) ≤
          a*edits x primes n := by
        unfold a
        linarith only [mul_le_mul_of_nonneg_left h hd.le]
      have hn' := hn.trans (mul_le_mul_of_nonneg_right hV hy)
      linarith only [hn',mul_le_mul_of_nonneg_left hu' ha.le,
        mul_lt_mul_of_pos_right ht (by positivity : (0:ℝ)<n)]
    have hhi := hgt.trans_le (Nat.cast_le.mpr (failures_mono x n hsub))
    have hp : (0:ℝ) < edits x primes n :=
      (lt_of_le_of_lt (by positivity) hhi).trans_le (Nat.cast_le.mpr (failures_le x n (e n)))
    exact (le_max_left ..).trans_lt ((lt_div_iff₀ hp).mpr hhi)
  · exact Eventually.of_forall fun n ↦ (div_le_one_of_le₀
      (Nat.cast_le.mpr (failures_le x n (e n))) (Nat.cast_nonneg _)).trans_lt hc

end RokickiConstant.GapModel.MovingMod
