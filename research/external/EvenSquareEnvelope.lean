/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.external.EvenSquareContinuity
import research.external.EvenSquareMeasurable

/-! # Finite observations of an exact value -/

open MeasureTheory Filter Topology
namespace RokickiConstant.EvenSquares

/-- Residues matching some representation of x at every observed coordinate,
but representing a different number. -/
def excess (x : ℝ) (n : ℕ) : Set Stream :=
  {τ | readStream τ ≠ x ∧ ∃ ω, readStream ω = x ∧ initial n ω = initial n τ}

theorem excess_measurable (x : ℝ) (n : ℕ) : MeasurableSet (excess x n) := by
  have hm : MeasurableSet {τ | readStream τ ≠ x} :=
    (readStream_measurable (measurableSet_singleton x)).compl
  refine hm.inter (measurable_initial_set (n := n) ?_)
  rintro ω τ h ⟨v, hv, he⟩
  exact ⟨v, hv, he.trans h⟩

private theorem excess_anti (x : ℝ) : Antitone (excess x) := by
  rintro n m h τ ⟨hne, ω, hw, he⟩
  refine ⟨hne, ω, hw, ?_⟩
  funext i
  exact congrFun he ⟨i.val, Finset.range_mono (Nat.succ_le_succ h) i.property⟩

theorem excess_zero (x : ℝ) : Tendsto (fun n ↦ streamLaw.real (excess x n)) atTop (𝓝 0) := by
  have h : streamLaw (⋂ n, excess x n) = 0 := by
    refine measure_mono_null ?_ (ae_iff.mp keep_infinite)
    intro τ h hτ
    have hm := Set.mem_iInter.mp h
    have hd : 0 < dist x (readStream τ) := dist_pos.mpr (hm 0).1.symm
    obtain ⟨n, hn⟩ := (readStream_close hτ hd).exists
    obtain ⟨_, ω, hw, he⟩ := hm n
    exact (lt_irrefl _ (hw ▸ hn ω he.symm : dist x (readStream τ) < dist x (readStream τ)))
  have ht := tendsto_measure_iInter_atTop (μ := streamLaw)
    (fun n ↦ (excess_measurable x n).nullMeasurableSet) (excess_anti x)
    ⟨0, measure_ne_top _ _⟩
  rw [h] at ht
  simpa only [ENNReal.toReal_zero, Function.comp_def, Measure.real] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht

end RokickiConstant.EvenSquares
