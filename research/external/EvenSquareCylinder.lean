/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.external.EvenSquareCRT
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Equidistribution of the residue streams for finite tests -/

open MeasureTheory Filter Finset Topology
namespace RokickiConstant.EvenSquares

/-- The ordinary empirical average of the first X half-exponents. -/
noncomputable def streamAverage (h : Stream → ℝ) (X : ℕ) : ℝ :=
  (∑ i ∈ range X, h (residues (i + 1))) / X

/-- Arbitrary real functions of finitely many residues average to their exact
product-measure integrals. -/
theorem cylinder_limit (n : ℕ) (g : Initial n → ℝ) :
    Tendsto (streamAverage (g ∘ initial n)) atTop (𝓝 (∫ ω, g (initial n ω) ∂streamLaw)) := by
  classical
  let S (a : Initial n) := {ω | initial n ω = a}
  let H (a : Initial n) := (S a).indicator (fun _ ↦ g a)
  have hm (a) : MeasurableSet (S a) := initial_measurable n (measurableSet_singleton a)
  have he (ω) : g (initial n ω) = ∑ a, H a ω := by
    rw [sum_eq_single (initial n ω)]
    · simp [H, S]
    · intro b _ hb
      exact Set.indicator_of_notMem (show ω ∉ S b from hb.symm) _
    · simp
  have ht (a : Initial n) : Tendsto (streamAverage (H a)) atTop (𝓝 (∫ ω, H a ω ∂streamLaw)) := by
    rw [show (∫ ω, H a ω ∂streamLaw) = streamLaw.real (S a) * g a from
      integral_indicator_const (g a) (hm a)]
    refine ((initial_limit n a).mul_const (g a)).congr fun X ↦ ?_
    unfold streamAverage proportion
    rw [div_mul_eq_mul_div, ← sum_boole, sum_mul]
    congr 1
    refine sum_congr rfl fun i _ ↦ ?_
    simp [H, S, Set.indicator, ite_mul]
  simp_rw [he]
  rw [integral_finsetSum _ (fun a _ ↦ (integrable_const _).indicator (hm a))]
  refine (tendsto_finsetSum _ (fun a _ ↦ ht a)).congr fun X ↦ ?_
  unfold streamAverage
  simp only [Function.comp_apply, he, ← sum_div]
  rw [sum_comm]

end RokickiConstant.EvenSquares
