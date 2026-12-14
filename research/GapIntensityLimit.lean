/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.GapWeightMass

/-! # A conditional criterion using one weighted count of future primes -/

open Finset Filter Real Topology
namespace RokickiConstant.GapCarry
open ErdosTailOrbit ErdosPrimeSeries

private theorem boundary_rate :
    Tendsto (fun N : ℕ ↦ (1:ℝ)/N) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

theorem weightMassLaw_proof : weightMassLaw := by
  rintro ⟨η,hη,hdev⟩ q hq
  have hd : Tendsto (fun k : ℕ ↦ (2:ℝ)/2^k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have hε : 0 < η / 100 := by positivity
  filter_upwards [hd.eventually (gt_mem_nhds hε)] with k hk L hL
  let d := (2:ℝ)/2^k
  have hd' : 0 < d := by unfold d; positivity
  refine ⟨η/16*d^k, by positivity, ?_⟩
  filter_upwards [hdev, eventually_gt_atTop 1, boundary_rate.eventually (gt_mem_nhds hε),
    hL.eventually (gt_mem_nhds hε), (shellTailLaw_proof L hL).eventually
      (gt_mem_nhds (show 1 < 1 + η/100 by linarith))] with N hN hn h₁ h₂ h₃
  have hn' : 1 < (N:ℝ) := by exact_mod_cast hn
  have hx := log_pos hn'
  have ha := (div_lt_iff₀ (by positivity)).mp h₁
  have hb := (div_lt_iff₀ (by positivity)).mp h₂
  have hc : (primeTail (2*N+L N) - primeTail (N+L N)) / log N < (1 + η/100) * N := by
    rw [div_lt_iff₀ (by positivity)] at h₃ ⊢
    linarith
  have h := deviation_weight_bound hq N (L N) k hx
  have ht : η/8*N ≤ 2 * weightMass q.den N (L N) k (log N) / d^k := by
    unfold d
    linarith only [h, hN, ha, hb, hc, mul_lt_mul_of_pos_right hk (by positivity : 0 < (N:ℝ)),
      mul_pos hη (by positivity : 0 < (N:ℝ))]
  linarith [(le_div_iff₀ (by positivity)).mp ht]

theorem intensityCriterion_proof : intensityCriterion := by
  intro hd h
  rintro ⟨q,hq⟩
  obtain ⟨k,⟨L,δ,hδ,hL,hD,hw⟩,hm,hk⟩ := ((h q.den q.pos).and_eventually
    ((weightMassLaw_proof hd q hq).and (eventually_ge_atTop 2))).exists
  obtain ⟨η,hη,hη'⟩ := hm L hL
  let ε := δ*η/4
  have hε : 0 < ε := by unfold ε; positivity
  have hu := ((shellTailLaw_proof L hL).mul hD).const_mul (q.den:ℝ)
  rw [mul_zero, mul_zero] at hu
  obtain ⟨N,hf,hm,hu',hb,hn⟩ := ((hw ε hε).and_eventually
    (hη'.and ((hu.eventually (gt_mem_nhds hε)).and
      ((boundary_rate.eventually (gt_mem_nhds hε)).and (eventually_gt_atTop 1))))).exists
  have hn' : 1 < (N:ℝ) := by exact_mod_cast hn
  have hx := log_pos hn'
  have ha := intensityLaw_proof q hq N (L N) k hk (log N) hx
  have ht : (q.den:ℝ) * (primeTail (2*N+L N) - primeTail (N+L N)) / 2^L N < ε*N := by
    field_simp at hu' ⊢
    linarith
  have hb' := (div_lt_iff₀ (by positivity)).mp hb
  unfold ε at ht hb' hf
  linarith only [ha, ht, hb', hf, mul_le_mul_of_nonneg_left hm hδ.le,
    mul_pos (mul_pos hδ hη) (by positivity : 0 < (N:ℝ))]

end RokickiConstant.GapCarry
