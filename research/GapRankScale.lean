/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapRankTargets
import research.GapSignatureRank
import research.GapPacketScale

/-! # The short rank test and its explicit scales -/

open Filter Finset Real
namespace RokickiConstant.GapCarry

private theorem binary_log_tendsto : Tendsto (Nat.log 2) atTop atTop := by
  refine tendsto_atTop.2 fun i ↦ ?_
  filter_upwards [eventually_ge_atTop (2^i)] with N hn
  exact Nat.le_log_of_pow_le (by decide) hn

theorem rankPeriod_pos (N : ℕ) : 0 < rankPeriod N := collisionPeriodLaw_proof.1 _

theorem rankPeriod_bound :
    ∀ᶠ N : ℕ in atTop, (rankPeriod N:ℝ) ≤ 1/log 2 * log N := by
  filter_upwards [binary_log_tendsto.eventually collisionPeriodLaw_proof.2.1,
    eventually_gt_atTop 1] with N hh hn
  have hm : rankPeriod N ≤ Nat.log 2 N :=
    (Nat.le_self_pow (by decide : 3 ≠ 0) _).trans hh
  have ha : (2:ℝ)^Nat.log 2 N ≤ N := by
    exact_mod_cast Nat.pow_log_le_self 2 (show N ≠ 0 by omega)
  have hb := log_le_log (by positivity) ha
  rw [log_pow] at hb
  rw [one_div,inv_mul_eq_div]
  exact (Nat.cast_le.mpr hm).trans ((le_div_iff₀ (log_pos (by norm_num))).mpr hb)

theorem rankDepth_bound : ∀ᶠ N : ℕ in atTop, 2*rankDepth N ≤ N := by
  filter_upwards [packetDepth_small.eventually_le_const (by norm_num : (0:ℝ)<1),
    eventually_gt_atTop 0] with N hh hn
  have hu : packetDepth N ≤ N :=
    by simpa using (div_le_iff₀ (by positivity : 0 < (N:ℝ))).mp hh
  unfold packetDepth precisionBits at hu
  unfold rankDepth precisionBits
  omega

theorem log_le_rankModulus {N : ℕ} (hn : 1 < N) : log N ≤ (2:ℝ)^rankDepth N := by
  refine (log_le_packetBase hn).trans ?_
  unfold packetBase rankDepth
  push_cast
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem shortRankCriterion_proof : shortRankCriterion := by
  intro h
  by_contra hq
  have hd : ∀ t : ℕ, 0 < t → ∀ᶠ N in atTop, t ∣ rankPeriod N :=
    fun t ht ↦ binary_log_tendsto.eventually (collisionPeriodLaw_proof.2.2 t ht)
  obtain ⟨η,hη,hp⟩ := pastRankGapAt_of_label (pastLabelLawAt_of_divisibility hd)
  obtain ⟨N,ha,hb,hL,hn⟩ := ((h (η/2) (by positivity)).and_eventually
    ((hp hq).and (rankDepth_bound.and (eventually_gt_atTop 1)))).exists
  obtain ⟨f,hf,hu⟩ := hb _ hL
  have hx := log_pos (show 1 < (N:ℝ) by exact_mod_cast hn)
  exact (not_lt_of_ge ((ha f hf).trans hu))
    (mul_lt_mul_of_pos_right (by linarith) (by positivity))

end RokickiConstant.GapCarry
