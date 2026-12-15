/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapCollisionEdit
import research.GapPacketRound
import research.GapPacketScale
import research.GapMovingPhase
import research.GapMeanScale

/-! # A single statistic using only finitely many prime gaps on each shell -/

open Filter Finset Real Topology
namespace RokickiConstant.GapCarry
open ErdosTailOrbit ErdosPrimeSeries

theorem packet_disagreements {N : ℕ} {q : ℚ} (hq : (q:ℝ) = primeSeries)
    (hb : q.den < packetBase N) :
    (((Ico N (2*N)).filter fun i ↦ roundedPacket N i ≠ ⌊gapTail i⌋₊).card:ℝ) *
      (packetBase N:ℝ)^3 ≤ primeTail (2*N+packetDepth N) - primeTail (N+packetDepth N) := by
  rw [← sum_terminal,← nsmul_eq_mul,← sum_const]
  refine le_trans (sum_le_sum ?_)
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ ↦ (gapTail_positive _).le))
  intro i hi
  exact le_of_not_ge fun h ↦ (mem_filter.mp hi).2 (roundedPacket_exact hq hb h)

theorem packetTransferLaw_proof : packetTransferLaw := by
  intro hr
  obtain ⟨q,hq⟩ := not_not.mp hr
  have ht := shellTailLaw_proof _ packetDepth_small
  have hl := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually_le_const (by norm_num : (1:ℝ)<2),
    hl.eventually_gt_atTop q.den,eventually_gt_atTop 1] with N hm ha hn
  have hx := log_pos (show 1 < (N:ℝ) by exact_mod_cast hn)
  have hu := log_le_packetBase hn
  have hb : q.den < packetBase N := Nat.cast_lt.mp (ha.trans_le hu)
  have hc := packet_disagreements hq hb
  have hp := collisionPeriodLaw_proof.1 N
  have he := collision_edit (N := N) hp (roundedPacket N) (fun i ↦ ⌊gapTail i⌋₊)
  refine (mul_le_mul_of_nonneg_left he hx.le).trans ?_
  let A := ((Ico N (2*N)).filter fun i ↦ roundedPacket N i ≠ ⌊gapTail i⌋₊).card
  have hw : (A:ℝ)*log N^3 ≤ 2*(N*log N) :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le hu 3) (Nat.cast_nonneg A)).trans
      (hc.trans ((div_le_iff₀ (by positivity)).mp hm))
  change log N * (2*(A:ℝ)/N) ≤ 4/log N
  apply le_of_mul_le_mul_right _ hx
  field_simp
  apply le_of_mul_le_mul_right _ hx
  linarith only [hw]

theorem packetCollisionCriterion_proof : packetCollisionCriterion := by
  intro h
  by_contra hq
  apply hq
  apply movingCollisionCriterion_proof
  intro ε he
  have hh : 0 < ε/2 := by positivity
  have hl := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have ht := (tendsto_const_nhds (x := (4:ℝ))).div_atTop hl
  refine ((h _ hh).and_eventually ((packetTransferLaw_proof hq).and
    ((ht.eventually_le_const hh).and (eventually_gt_atTop 1)))).mono ?_
  rintro N ⟨ha,hb,hc,hn⟩
  have hu := hb.trans hc
  have hx := log_pos (show 1 < (N:ℝ) by exact_mod_cast hn)
  have hv := mul_le_mul_of_nonneg_left
    (neg_le_abs (packetCollision N-phaseCollision N (collisionPeriod N))) hx.le
  linarith

end RokickiConstant.GapCarry
