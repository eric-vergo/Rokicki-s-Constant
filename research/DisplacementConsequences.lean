/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.ProportionalDisplacement
import research.ThresholdDisplacement

/-! # Rational countermodels with unbounded secondary threshold displacement -/

open Filter Real
open scoped Topology
namespace RokickiConstant.ErdosResidueTargets

/-- Positive slopes give an unbounded difference in the numbers of terms below a dyadic threshold. -/
theorem tendsto_thresholdDeficit {x : ℕ → ℕ} {c : ℝ} (hc : 0<c)
    (h : Tendsto (fun k : ℕ ↦ ((dyadicCount k : ℝ)-threshold x k)*
      (k*log 2)^2/2^k) atTop (𝓝 c)) :
    Tendsto (fun k : ℕ ↦ (dyadicCount k : ℝ)-threshold x k) atTop atTop := by
  have hg := tendsto_pow_const_mul_const_pow_of_abs_lt_one 2 (r := (1/2:ℝ)) (by norm_num)
  have hs : Tendsto (fun k : ℕ ↦ ((k:ℝ)*log 2)^2/2^k) atTop (𝓝 0) := by
    convert hg.mul_const (log 2 ^ 2) using 1
    · funext k
      rw [one_div_pow]
      ring
    · simp
  have hi : Tendsto (fun k : ℕ ↦ (((k:ℝ)*log 2)^2/2^k)⁻¹) atTop atTop := by
    apply tendsto_inv_nhdsGT_zero.comp
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hs,?_⟩
    filter_upwards [eventually_ge_atTop 1] with k hk
    change 0<((k:ℝ)*log 2)^2/2^k
    positivity
  refine (h.pos_mul_atTop hc hi).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hL : 0<log 2 := log_pos one_lt_two
  have hk' : (k:ℝ) ≠ 0 := by positivity
  field_simp

/-- Rational replacement sums occur even with an unbounded dyadic threshold deficit. -/
theorem exists_rational_displaced_threshold (h : thresholdDisplacementLaw) (M N : ℕ)
    (hM : 0 < M) {c : ℝ} (hc : c ∈ Set.Ioc 0 1) :
    ∃ (q : ℚ) (x : ℕ → ℕ), respects x M (N+1) id ∧ hasValue x q ∧
      Tendsto (fun n ↦ ((x n:ℝ)-p n)/n) atTop (𝓝 c) ∧
      Tendsto (fun k ↦ (dyadicCount k:ℝ)-threshold x k) atTop atTop := by
  obtain ⟨q,x,hx,hq,hc'⟩ := rationalSumWithDisplacement_proof M N hM c ⟨hc.1.le,hc.2⟩
  exact ⟨q,x,hx,hq,hc', tendsto_thresholdDeficit hc.1 (h x c hx.1.1 hx.2.1 hc')⟩

end RokickiConstant.ErdosResidueTargets
