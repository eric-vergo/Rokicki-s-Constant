/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
-/
import research.DigitTauber
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! # A bounded sequence has zero mean exactly when its Abel averages vanish -/

open Filter Topology Finset
namespace RokickiConstant.Tauber

private theorem cumulative_bound {a : ℕ → ℝ} (ha : ∀ i, |a i| ≤ 1)
    (h : Tendsto (fun N : ℕ ↦ (∑ i ∈ range N, a i) / (N:ℝ)) atTop (𝓝 0))
    {ε : ℝ} (he : 0 < ε) :
    ∃ B : ℝ, ∀ n : ℕ, |∑ i ∈ range (n+1), a i| ≤ ε*n + B := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp h ε he)
  refine ⟨M+ε,fun n ↦ ?_⟩
  by_cases hn : M ≤ n+1
  · have hh := hM _ hn
    rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos (by positivity : 0 < ((n+1:ℕ):ℝ)),
      div_lt_iff₀ (by positivity : 0 < ((n+1:ℕ):ℝ))] at hh
    push_cast at hh
    linarith [Nat.cast_nonneg (α := ℝ) M]
  · have hh := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s := range (n+1)) fun i _ ↦ ha i)
    simp only [sum_const,card_range,nsmul_eq_mul,mul_one] at hh
    have hle : ((n+1:ℕ):ℝ) ≤ M := Nat.cast_le.mpr (le_of_not_ge hn)
    linarith [show 0 ≤ ε*n by positivity]

theorem bounded_summable {a : ℕ → ℝ} (ha : ∀ i, |a i| ≤ 1)
    {s : ℝ} (hs : 0 ≤ s) (hs' : s < 1) : Summable (fun i ↦ ‖a i * s^i‖) := by
  apply Summable.of_nonneg_of_le (fun i ↦ norm_nonneg _) _
    (summable_geometric_of_lt_one hs hs')
  intro i
  rw [norm_mul, Real.norm_eq_abs,Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_left (by positivity) (ha i)

private theorem abel_bound {a : ℕ → ℝ} (ha : ∀ i, |a i| ≤ 1)
    {s ε B : ℝ} (hs : 0 ≤ s) (hs' : s < 1)
    (hb : ∀ n : ℕ, |∑ i ∈ range (n+1), a i| ≤ ε*n+B) :
    |(1-s) * ∑' i, a i * s^i| ≤ ε*s + B*(1-s) := by
  have hg := hasSum_geometric_of_lt_one hs hs'
  have hgn : Summable fun i : ℕ ↦ ‖s^i‖ := by
    simpa [norm_pow, Real.norm_of_nonneg hs] using hg.summable
  have hh := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm (bounded_summable ha hs hs') hgn
  have he (n : ℕ) :
      (∑ k ∈ range (n+1), a k * s^k * s^(n-k)) = (∑ k ∈ range (n+1), a k) * s^n := by
    rw [sum_mul]
    apply sum_congr rfl
    intro k hk
    rw [mul_assoc, ← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hk))]
  simp_rw [he,hg.tsum_eq] at hh
  have hM := ((hasSum_coe_mul_geometric_of_norm_lt_one
    (show ‖s‖ < 1 by rwa [Real.norm_of_nonneg hs])).mul_left ε).add (hg.mul_left B)
  let t := fun n : ℕ ↦ (∑ k ∈ range (n+1), a k) * s^n
  have hle (n : ℕ) : ‖t n‖ ≤ ε*(n*s^n)+B*s^n := by
    unfold t
    rw [norm_mul,Real.norm_eq_abs,
      Real.norm_of_nonneg (by positivity),← mul_assoc,← add_mul]
    exact mul_le_mul_of_nonneg_right (hb n) (by positivity)
  have ht := Summable.of_nonneg_of_le (fun n ↦ norm_nonneg (t n)) hle hM.summable
  have hh' := (norm_tsum_le_tsum_norm ht).trans ((ht.tsum_le_tsum hle hM.summable).trans_eq hM.tsum_eq)
  change _ ≤ ε*(s/(1-s)^2)+B*(1-s)⁻¹ at hh'
  change _ = ∑' n, t n at hh
  rw [Real.norm_eq_abs,← hh,abs_mul,abs_inv,abs_of_pos (sub_pos.mpr hs')] at hh'
  rw [abs_mul,abs_of_pos (sub_pos.mpr hs')]
  have hp := sub_pos.mpr hs'
  field_simp at hh'
  linarith

theorem bounded_iff {a : ℕ → ℝ} (ha : ∀ i, |a i| ≤ 1) :
    Tendsto (fun N : ℕ ↦ (∑ i ∈ range N, a i) / (N:ℝ)) atTop (𝓝 0) ↔
    Tendsto (fun s : ℝ ↦ (1-s) * ∑' i, a i * s^i) (𝓝[<] 1) (𝓝 0) := by
  refine ⟨fun h ↦ ?_, boundedTauberLaw_proof a ha⟩
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨B,hb⟩ := cumulative_bound ha h (half_pos he)
  have ht : Tendsto (fun s : ℝ ↦ ε/2*s+B*(1-s)) (𝓝[<] 1) (𝓝 (ε/2)) := by
    have h₁ := tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[<] (1:ℝ) ≤ 𝓝 1)
    simpa using (h₁.const_mul (ε/2)).add ((h₁.const_sub 1).const_mul B)
  filter_upwards [ht.eventually (gt_mem_nhds (half_lt_self he)),self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)] with s hh hs' hs
  rw [Real.dist_eq,sub_zero]
  exact (abel_bound ha (show 0 < s from hs).le hs' hb).trans_lt hh

end RokickiConstant.Tauber

#print axioms RokickiConstant.Tauber.bounded_iff
