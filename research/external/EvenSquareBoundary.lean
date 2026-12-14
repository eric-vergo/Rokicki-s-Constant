/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.external.EvenSquareSeparationTargets
import research.external.EvenSquareWeak
import research.external.EvenSquareNoAtoms
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! # Ordinary frequencies at every continuity set of the limiting law -/

open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace RokickiConstant.EvenSquares

private noncomputable def empirical (X : ℕ) : ProbabilityMeasure ℝ :=
  if h : X = 0 then ⟨biasMeasure, inferInstance⟩ else
    ⟨(X : ℝ≥0∞)⁻¹ • ∑ i ∈ range X, Measure.dirac (classMass (2 * (i + 1))), by
      constructor
      rw [Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul]
      simp [ENNReal.inv_mul_cancel, h]⟩

private theorem empirical_eq {X : ℕ} (hX : X ≠ 0) :
    (empirical X : Measure ℝ) =
      (X : ℝ≥0∞)⁻¹ • ∑ i ∈ range X, Measure.dirac (classMass (2 * (i + 1))) := by
  cases X
  · contradiction
  · rfl

private theorem empirical_limit :
    Tendsto empirical atTop (𝓝 (⟨biasMeasure, inferInstance⟩ : ProbabilityMeasure ℝ)) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  refine (weakLimit_biasMeasure.2.2 f f.continuous).congr' ?_
  filter_upwards [eventually_ne_atTop 0] with X hX
  simp only [empirical_eq hX, integral_smul_measure,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
  rw [integral_finsetSum_measure (fun _ _ ↦ integrable_dirac (by simp))]
  simp only [integral_dirac, div_eq_inv_mul]

/-- In particular this applies to all intervals with either choice of endpoints. -/
theorem boundaryLaw_proof : boundaryLaw := by
  classical
  intro S hS
  have ht := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    empirical_limit (E := S) hS
  refine ((ENNReal.tendsto_toReal (measure_ne_top biasMeasure S)).comp ht).congr' ?_
  filter_upwards [eventually_ne_atTop 0] with X hX
  simp only [Function.comp_apply, empirical_eq hX,
    Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_natCast]
  rw [ENNReal.toReal_sum (f := fun i : ℕ ↦ Measure.dirac (classMass (2 * (i + 1))) S)
    (fun _ _ ↦ measure_ne_top _ _), proportion, ← sum_boole,
    div_eq_inv_mul]
  congr 1
  apply sum_congr rfl
  intro i hi
  by_cases h : classMass (2 * (i + 1)) ∈ S <;> simp [Measure.dirac_apply, h]

theorem finite_frequency {S : Set ℝ} (hS : S.Finite) :
    Tendsto (proportion fun m ↦ classMass (2 * m) ∈ S) atTop (𝓝 0) := by
  let _ := biasMeasure_noAtoms
  have hb : frontier S ⊆ S := frontier_subset_closure.trans hS.isClosed.closure_eq.le
  simpa only [Measure.real, hS.measure_zero biasMeasure, ENNReal.toReal_zero] using
    boundaryLaw_proof S ((hS.subset hb).measure_zero biasMeasure)

end RokickiConstant.EvenSquares
