/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.external.EvenSquareCutoff

/-! # Natural density of downward bias among the even radices -/

open Filter Finset Topology
namespace RokickiConstant.EvenSquares

theorem multiple_limit (d : ℕ) :
    Tendsto (fun X : ℕ ↦ ((X / d : ℕ) : ℝ) / X) atTop (𝓝 (d : ℝ)⁻¹) := by
  have h := (tendsto_nat_floor_mul_div_atTop (by positivity : 0 ≤ (d : ℝ)⁻¹)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa only [Function.comp_def, inv_mul_eq_div, Nat.floor_div_natCast, Nat.floor_natCast] using h

theorem cutoff_limit (n : ℕ) :
    Tendsto (fun X : ℕ ↦ (cutoffCount n X : ℝ) / X) atTop (𝓝 (partialFrequency n)) := by
  induction n with
  | zero => simp [cutoff_zero, partialFrequency]
  | succ n ih =>
    rw [partial_succ]
    by_cases h : oddPrime n % 4 = 1
    · simp only [cutoff_succ n, if_pos h, add_div, sub_div]
      exact ih.add ((multiple_limit _).sub (multiple_limit _))
    · simp only [cutoff_succ n, if_neg h, add_zero]
      exact ih

/-- Natural density along the even radices, after taking each prime limit separately. -/
theorem below_limit :
    Tendsto (fun X : ℕ ↦ (belowCount X : ℝ) / X) atTop (𝓝 downward) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨n, hn⟩ := (downward_limit.eventually (lt_mem_nhds ha)).exists
    filter_upwards [(cutoff_limit n).eventually (lt_mem_nhds hn)] with X hX
    exact hX.trans_le (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (cutoff_bounds n X).1) (by positivity))
  · intro a ha
    have hu := downward_limit.add inv_modulus_zero
    rw [add_zero] at hu
    obtain ⟨n, hn⟩ := (hu.eventually (gt_mem_nhds ha)).exists
    filter_upwards [((cutoff_limit n).add (multiple_limit (modulus n))).eventually
      (gt_mem_nhds hn)] with X hX
    apply lt_of_le_of_lt _ hX
    rw [← add_div, ← Nat.cast_add]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (cutoff_bounds n X).2) (by positivity)

/-- The limiting fraction is irrational, with a strict primorial error bound. -/
theorem frequencyLaw_proof : frequencyLaw :=
  ⟨downward, below_limit, downward_limit, downward_irrational, downward_tail⟩

end RokickiConstant.EvenSquares
