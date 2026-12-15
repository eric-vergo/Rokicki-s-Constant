/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.DigitTauberCutoff

/-! # Recovering sharp prefix means from bounded Abel means -/

open Filter Topology Real Finset
namespace RokickiConstant
open Tauber

private theorem mesh_tendsto : Tendsto mesh atTop (𝓝[<] 1) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · unfold mesh
    simpa using tendsto_one_div_atTop_nhds_zero_nat.neg.rexp
  · filter_upwards [eventually_gt_atTop 0] with N hN
    exact exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity))

private theorem mesh_scale {N : ℕ} (hN : 0 < N) : 1 ≤ 2 * (1-mesh N) * N := by
  have hp : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hn : 0 < (N:ℝ) := by positivity
  have he : mesh N ≤ N / ((N:ℝ)+1) := by
    rw [mesh,exp_neg]
    apply le_trans (inv_anti₀ (by positivity) (add_one_le_exp (1/(N:ℝ))))
    exact le_of_eq (by field_simp; ring)
  have hm := (le_div_iff₀ (by positivity : 0 < (N:ℝ)+1)).mp he
  nlinarith [show mesh N * (N:ℝ) ≥ mesh N from
    le_mul_of_one_le_right (exp_pos _).le hp]

theorem boundedTauberLaw_proof : boundedTauberLaw := by
  intro a ha h
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hδ : 0 < ε/2 := by positivity
  have ht := (continuous_test ha h (cutoff (ε/2))
    (continuous_cutoff _ hδ).continuousOn).comp mesh_tendsto
  filter_upwards [Metric.tendsto_nhds.mp ht (ε/4) (by positivity),eventually_gt_atTop 0]
    with N hS hN
  have hx : 0 < 1-mesh N := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity)))
  simp only [Function.comp_apply,Real.dist_eq,sub_zero,abs_mul,abs_of_pos hx] at hS
  let b := ∑' i, testTerm a (cutoff (ε/2)) (mesh N) i
  have hb : |b| < ε/2 * N := by
    have hh := mul_lt_mul_of_pos_right hS (show 0 < (N:ℝ) by positivity)
    have h₁ := mul_le_mul_of_nonneg_right (mesh_scale hN) (abs_nonneg b)
    change (1-mesh N) * |b| * N < ε/4 * N at hh
    linarith
  have he : |(∑ i ∈ range N, a i) - b| ≤ ε/2 * N := cutoff_error ha _ hδ hN
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos (by positivity : 0 < (N:ℝ)),
    div_lt_iff₀ (by positivity : 0 < (N:ℝ))]
  have hh := abs_sub_le (∑ i ∈ range N, a i) b 0
  rw [sub_zero,sub_zero] at hh
  linarith

end RokickiConstant

#print axioms RokickiConstant.boundedTauberLaw_proof
