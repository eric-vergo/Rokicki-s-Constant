/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.PrimeGapDensity

/-! # Rare bounded exit tails within positive-proportion prime-string families -/

open Filter Finset
open scoped Topology
namespace RokickiConstant.GapCarry
open ErdosTailOrbit PrimeGapDensity

/-- Any positive-proportion family of prime starts has a vanishing proportion
with bounded gap tail a fixed number of indices later. This applies in
particular to a family of short internal congruence strings. -/
theorem tendsto_small_tail_within_strings (A : ℕ → Prop) [DecidablePred A] (L : ℕ)
    (B c : ℝ) (hc : 0 < c)
    (hA : ∀ᶠ N : ℕ in atTop, c * N ≤ #{n ∈ range N | A n}) :
    Tendsto (fun N : ℕ ↦
      (#{n ∈ range N | A n ∧ gapTail (n+L) ≤ B} : ℝ) / #{n ∈ range N | A n}) atTop (𝓝 0) := by
  classical
  have hbound (N : ℕ) : #{n ∈ range N | A n ∧ gapTail (n+L) ≤ B} ≤
      #{t ∈ range (N+L) | gapTail t ≤ B} := by
    apply card_le_card_of_injOn (fun n ↦ n+L)
    · intro n hn
      simp only [mem_coe, mem_filter, mem_range] at hn ⊢
      exact ⟨by omega,hn.2.2⟩
    · exact fun _ _ _ _ h ↦ Nat.add_right_cancel h
  have hshift := (tendsto_boundedGap_indexDensity B).comp (tendsto_add_atTop_nat L)
  have hrat : Tendsto (fun N : ℕ ↦ ((N+L : ℕ) : ℝ)/N) atTop (𝓝 1) := by
    have h := (tendsto_const_div_atTop_nhds_zero_nat (L : ℝ)).const_add 1
    simpa only [add_zero] using h.congr' (by
      filter_upwards [eventually_gt_atTop 0] with N hN
      push_cast
      field_simp)
  have hs := (hshift.mul hrat).div_const c
  simp only [zero_mul,zero_div] at hs
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs
  · exact Eventually.of_forall fun _ ↦ by positivity
  · filter_upwards [hA,eventually_gt_atTop 0] with N hcount hN
    have hp : (0 : ℝ) < N := by exact_mod_cast hN
    have hnp : (0 : ℝ) < ↑(N+L : ℕ) := by positivity
    change _ ≤ ((#{t ∈ range (N+L) | gapTail t ≤ B} : ℝ) / (N+L : ℕ) * (↑(N+L : ℕ)/N)) / c
    rw [div_mul_div_cancel₀ hnp.ne', div_div, mul_comm (N : ℝ) c]
    exact div_le_div₀ (by positivity) (by exact_mod_cast hbound N) (mul_pos hc hp) hcount

end RokickiConstant.GapCarry
