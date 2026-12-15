/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapPacketCollisionTargets

/-! # Size of the finite collision test -/

open Filter Real Topology
namespace RokickiConstant.GapCarry

theorem log_le_packetBase {N : ℕ} (hn : 1 < N) : log N ≤ packetBase N := by
  let k := Nat.log 2 N
  have ha : (N:ℝ) ≤ (2:ℝ)^(k+1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le
  have hb : k+1 ≤ packetBase N := Nat.lt_pow_succ_log_self (by decide : 1 < 2) k
  refine (log_le_log (by positivity) ha).trans ?_
  rw [log_pow]
  exact (mul_le_of_le_one_right (Nat.cast_nonneg _) (by
    linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)])).trans (Nat.cast_le.mpr hb)

theorem packetDepth_small :
    Tendsto (fun N : ℕ ↦ (packetDepth N : ℝ)/N) atTop (𝓝 0) := by
  have ht := (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (4/log 2)
  rw [mul_zero] at ht
  refine squeeze_zero' (Eventually.of_forall (fun _ ↦ by positivity)) ?_ ht
  filter_upwards [eventually_gt_atTop 1] with N hn
  have hk : precisionBits N ≤ Nat.log 2 N :=
    Nat.log_lt_self 2 (Nat.log_pos_iff.mpr ⟨hn,by decide⟩).ne'
  have hx : 0 < log 2 := log_pos (by norm_num)
  have ha : (2:ℝ)^(Nat.log 2 N) ≤ N := by
    exact_mod_cast Nat.pow_log_le_self 2 (show N ≠ 0 by omega)
  have hb := log_le_log (by positivity) ha
  rw [log_pow] at hb
  have hc := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hx.le).trans hb
  simp only [Function.comp_apply,id_eq,packetDepth,Nat.cast_mul,Nat.cast_ofNat]
  field_simp
  linarith

end RokickiConstant.GapCarry
