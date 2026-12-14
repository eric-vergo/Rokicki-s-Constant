/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.GapForecastTargets

/-! # A rational sum limits how well large forward packets can cover a shell -/

open Filter Finset Real Topology
namespace RokickiConstant.GapCarry
open ErdosTailOrbit ErdosPrimeSeries

private theorem pointwise_forecast {q : ℚ} (hq : (q : ℝ) = primeSeries)
    {i j L : ℕ} (hs : signature i L = signature j L) (k : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    min ((blockNumerator (j+L) k : ℝ) / 2^k) c ≤
      gapTail (i+L) + c * q.den / 2^L * gapTail (j+L) := by
  have hp : 0 < (q.den : ℝ) := by exact_mod_cast q.pos
  have hi := gapTail_positive (i+L)
  have hj := gapTail_positive (j+L)
  rcases le_or_gt (gapTail (j+L)) (gapTail (i+L)) with h | h
  · refine (min_le_left _ _).trans (le_add_of_le_of_nonneg (le_trans ?_ h) (by positivity))
    rw [div_le_iff₀ (by positivity), mul_comm]
    exact (future_bounds (j+L) k).1.le
  obtain ⟨z,hz⟩ := pairLatticeLaw_proof q hq i j L hs
  have ht := mul_pos hp (sub_pos.mpr h)
  rw [hz] at ht
  have hz' : (1:ℝ) ≤ z := by
    have : 0 < (z : ℝ) := pos_of_mul_pos_right ht (by positivity)
    exact_mod_cast Int.add_one_le_of_lt (show (0:ℤ) < z by exact_mod_cast this)
  have hl : (2:ℝ)^L ≤ q.den * gapTail (j+L) := by
    linarith [mul_le_mul_of_nonneg_left hz' (by positivity : 0 ≤ (2:ℝ)^L), mul_pos hp hi]
  refine (min_le_right _ _).trans (le_add_of_nonneg_of_le hi.le ?_)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_assoc]
  exact mul_le_mul_of_nonneg_left hl hc

theorem forecastLaw_proof : forecastLaw := by
  intro q hq N L K k c hc f h
  obtain ⟨hm, hs, hK⟩ := h
  have hr : ∑ i ∈ Ico N (2*N), gapTail (f i+L) ≤
      K * ∑ i ∈ Ico N (2*N), gapTail (i+L) := by
    rw [← sum_fiberwise_of_maps_to hm, mul_sum]
    refine sum_le_sum fun j hj ↦ ?_
    calc
      _ = ∑ _i ∈ (Ico N (2*N)).filter (f · = j), gapTail (j+L) := by
        exact sum_congr rfl fun i hi ↦ by rw [(mem_filter.mp hi).2]
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hK j hj)) (gapTail_positive _).le
  unfold forecastScore
  refine (sum_le_sum fun i hi ↦ pointwise_forecast hq (hs i hi) k hc).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← sum_terminal]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hr (by positivity))).trans_eq ?_
  ring

theorem forecastCriterion_proof : forecastCriterion := by
  rintro ⟨k,L,K,c,δ,hd,hc,hL,hK,hh⟩ ⟨q,hq⟩
  have ht := ((hK.mul_const (q.den : ℝ)).const_add 1).mul (shellTailLaw_proof L hL)
  rw [zero_mul, add_zero, one_mul] at ht
  obtain ⟨N,⟨f,hf,hw⟩,hu,hn⟩ := (hh.and_eventually
    ((ht.eventually (gt_mem_nhds (show (1:ℝ) < 1+δ by linarith))).and
      (eventually_gt_atTop 1))).exists
  have hn' : 1 < (N : ℝ) := by exact_mod_cast hn
  have hp := log_pos hn'
  rw [← mul_div_assoc] at hu
  exact (not_lt_of_ge (forecastLaw_proof q hq N (L N) (K N) k (c N) (hc N) f hf))
    (((div_lt_iff₀ (by positivity)).mp hu).trans hw)

end RokickiConstant.GapCarry
