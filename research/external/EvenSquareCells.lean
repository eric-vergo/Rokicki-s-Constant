/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.external.EvenSquareCellBounds
import research.external.EvenSquareRange

/-! # The positive frequency of every dyadic interval among even radices -/

open Filter Finset Topology
namespace RokickiConstant.EvenSquares

/-- Limiting frequency of the dyadic interval with index j at depth k. -/
noncomputable def cellMass (k j : ℕ) : ℝ := ⨆ N, cellApprox k j N

theorem approx_limit (k j : ℕ) : Tendsto (cellApprox k j) atTop (𝓝 (cellMass k j)) := by
  refine tendsto_atTop_ciSup (approx_mono k j) ⟨1, ?_⟩
  rintro _ ⟨N, rfl⟩
  exact proportion_le_one _ _

theorem approx_error_zero (k : ℕ) :
    Tendsto (fun N ↦ k / (oddPrime N : ℝ)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop
    (tendsto_natCast_atTop_atTop.comp oddPrime_strictMono.tendsto_atTop)

private theorem upper_limit (k j N : ℕ) :
    Tendsto (fun X : ℕ ↦ proportion (decidedCell k j N) X +
      k * (((X / oddPrime N : ℕ) : ℝ) / X)) atTop
      (𝓝 (cellApprox k j N + k / (oddPrime N : ℝ))) := by
  rw [div_eq_mul_inv (k : ℝ)]
  exact (decided_limit k j N).add ((multiple_limit _).const_mul _)

/-- First take each prime density, then count the even integers whose bias
lies in the prescribed open dyadic interval. -/
theorem cell_limit (k j : ℕ) :
    Tendsto (proportion (cell k j)) atTop (𝓝 (cellMass k j)) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨n, hn⟩ := ((approx_limit k j).eventually (lt_mem_nhds ha)).exists
    filter_upwards [(decided_limit k j n).eventually (lt_mem_nhds hn)] with X hX
    exact hX.trans_le (proportion_mono (fun _ _ h ↦ h.2) X)
  · intro a ha
    have hu := (approx_limit k j).add (approx_error_zero k)
    rw [add_zero] at hu
    obtain ⟨n, hn⟩ := (hu.eventually (gt_mem_nhds ha)).exists
    filter_upwards [(upper_limit k j n).eventually (gt_mem_nhds hn)] with X hX
    exact (undecided_bound k j n X).trans_lt hX

theorem cell_bounds (k j N : ℕ) :
    cellApprox k j N ≤ cellMass k j ∧ cellMass k j ≤ cellApprox k j N + k / (oddPrime N : ℝ) :=
  ⟨(approx_mono k j).ge_of_tendsto (approx_limit k j) N,
   le_of_tendsto_of_tendsto' (cell_limit k j) (upper_limit k j N) (undecided_bound k j N)⟩

theorem cell_positive {k j : ℕ} (hj : j < 2 ^ k) : 0 < cellMass k j := by
  classical
  have hp : 0 < (2 : ℝ) ^ k := by positivity
  obtain ⟨b, h4, hb, hl, hu⟩ := dense_probabilities (j / (2 : ℝ) ^ k)
    (((j : ℝ) + 1) / 2 ^ k) (by positivity)
    (by gcongr; linarith) (by rw [div_le_iff₀ hp, one_mul]; exact_mod_cast hj)
  obtain ⟨m, rfl⟩ := dvd_trans (by decide : 2 ∣ 4) h4
  have hc : cell k j m := by
    rw [div_lt_iff₀ hp, mul_comm] at hl
    rw [lt_div_iff₀ hp, mul_comm] at hu
    exact ⟨hl, hu⟩
  let f := Nat.nth (fresh (2 * m))
  let N := m + ∑ i ∈ range k, f i
  have hd : decidedCell k j N m := by
    refine ⟨fun i hi ↦ ?_, hc⟩
    have hsum := single_le_sum (f := f) (fun _ _ ↦ Nat.zero_le _) (mem_range.mpr hi)
    exact lt_of_lt_of_le (show f i < N + k by unfold N; omega) (oddPrime_strictMono.id_le _)
  have hm : m ≤ modulus (N + k) :=
    le_trans (show m ≤ N + k by unfold N; omega) (modulus_strict.id_le _)
  apply lt_of_lt_of_le _ (cell_bounds k j N).1
  unfold cellApprox proportion
  refine div_pos (Nat.cast_pos.mpr (card_pos.mpr ⟨m - 1, mem_filter.mpr
    ⟨mem_range.mpr (by omega), ?_⟩⟩)) (Nat.cast_pos.mpr (modulus_pos _))
  rwa [Nat.sub_add_cancel (by omega)]

/-- Every finite dyadic word occurs with positive natural density across even radices. -/
theorem cellLaw_proof : cellLaw :=
  fun k j hj ↦ ⟨cellMass k j, cell_positive hj, cell_limit k j, approx_limit k j, cell_bounds k j⟩

end RokickiConstant.EvenSquares
