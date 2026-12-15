/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.GapEntropy
import research.GapTailParity
import research.GapPhaseInformation

/-! # A one-bit loss against the geometric benchmark under rationality -/

open Filter Real Topology
namespace RokickiConstant.GapCarry
open ErdosTailOrbit ErdosPrimeSeries

theorem phaseCapLaw_proof : phaseCapLaw := by
  intro hq
  obtain ⟨t,ht,hp⟩ := rational_phase hq
  refine ⟨t,ht,?_⟩
  intro ε hε
  have hl := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have ha := shellTailLaw_proof (fun _ ↦ 0) (by simp)
  have hb := (tendsto_const_nhds (x := (2:ℝ))).div_atTop hl
  filter_upwards [hp,eventually_gt_atTop 1,
    (ha.add hb).eventually_lt_const (show 1+0 < 1+ε by linarith)] with N hN hn hu
  have hx := log_pos (show 1 < (N:ℝ) by exact_mod_cast hn)
  rw [phaseEntropy_halve N t _ hN]
  refine (phaseEntropy_le (show 0 < N by omega) ht _).trans ?_
  have he (i : ℕ) : ⌊gapTail i⌋₊ / 2 = ⌊gapTail i/2⌋₊ := by
    simpa using (Nat.floor_div_natCast (gapTail i) 2).symm
  simp_rw [he]
  refine (tail_entropy_upper hn (by norm_num : (0:ℝ) < 2)).trans ?_
  simp only [Function.comp_apply,Nat.add_zero] at hu
  rw [log_div hx.ne' (by norm_num),one_div,inv_div]
  linarith

theorem phaseCriterion_proof : phaseCriterion := by
  intro h
  by_contra hq
  obtain ⟨t,ht,hp⟩ := phaseCapLaw_proof hq
  obtain ⟨ε,he,hf⟩ := h t ht
  exact hf ((hp ε he).mono fun _ h ↦ not_lt.mpr h)

end RokickiConstant.GapCarry
