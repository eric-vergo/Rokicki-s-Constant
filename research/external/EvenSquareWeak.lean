/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.external.EvenSquareCylinder
import research.external.EvenSquareMeasurable
import research.external.EvenSquareContinuity
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Weak convergence of the empirical laws of the even-exponent probabilities -/

open MeasureTheory Filter Finset Topology
namespace RokickiConstant.EvenSquares

private noncomputable def upper (f : ℝ → ℝ) (n : ℕ) (a : Initial n) : ℝ :=
  sSup ((f ∘ readStream) '' {τ | initial n τ = a})

private theorem upper_le (f : ℝ → ℝ) (n : ℕ) (ω : Stream) (b : ℝ)
    (h : ∀ τ, initial n ω = initial n τ → f (readStream τ) ≤ b) :
    upper f n (initial n ω) ≤ b := by
  refine csSup_le ⟨_, ω, rfl, rfl⟩ ?_
  rintro _ ⟨τ, he, rfl⟩
  exact h τ (Eq.symm he)

private theorem le_upper {f : ℝ → ℝ} (hf : Continuous f) (n : ℕ) (ω : Stream) :
    f (readStream ω) ≤ upper f n (initial n ω) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.continuousOn (s := Set.Icc 0 1))
  refine le_csSup ⟨M, ?_⟩ ⟨ω, rfl, rfl⟩
  rintro _ ⟨τ, _, rfl⟩
  exact le_trans (le_abs_self _) (hM _ (readStream_mem τ))

private theorem upper_integral {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto (fun n ↦ ∫ ω, upper f n (initial n ω) ∂streamLaw) atTop
      (𝓝 (∫ ω, f (readStream ω) ∂streamLaw)) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.continuousOn (s := Set.Icc 0 1))
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ M)
    (fun n ↦ ((measurable_of_countable (upper f n)).comp
      (initial_measurable n)).aestronglyMeasurable) (integrable_const _) ?_ ?_
  · intro n
    apply Eventually.of_forall
    intro ω
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨(abs_le.mp (hM _ (readStream_mem ω))).1.trans (le_upper hf n ω),
      upper_le f n ω M fun τ _ ↦ (abs_le.mp (hM _ (readStream_mem τ))).2⟩
  · filter_upwards [keep_infinite] with ω hω
    rw [tendsto_order]
    constructor
    · intro b hb
      exact Eventually.of_forall fun n ↦ hb.trans_le (le_upper hf n ω)
    · intro b hb
      obtain ⟨c, hc, hc'⟩ := exists_between hb
      obtain ⟨ε, hε, he⟩ := Metric.eventually_nhds_iff.mp
        (hf.continuousAt.eventually (gt_mem_nhds hc))
      filter_upwards [readStream_close hω hε] with n hn
      exact lt_of_le_of_lt (upper_le _ _ _ c fun τ hτ ↦ (he (hn τ hτ)).le) hc'

private theorem eventual_upper {f : ℝ → ℝ} (hf : Continuous f)
    {b : ℝ} (hb : (∫ ω, f (readStream ω) ∂streamLaw) < b) :
    ∀ᶠ X in atTop, streamAverage (f ∘ readStream) X < b := by
  obtain ⟨n, hn⟩ := ((upper_integral hf).eventually (gt_mem_nhds hb)).exists
  filter_upwards [(cylinder_limit n (upper f n)).eventually (gt_mem_nhds hn)] with X hX
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right
    (sum_le_sum fun i _ ↦ le_upper hf n (residues (i + 1))) (Nat.cast_nonneg X)) hX

/-- The pushforward of the independent residue measure is the weak limit of the
ordinary empirical measures along the positive even exponents. -/
theorem weakLimit_biasMeasure : weakLimit biasMeasure := by
  refine ⟨inferInstance, biasMeasure_unit, fun f hf ↦ ?_⟩
  rw [biasMeasure, integral_map readStream_measurable.aemeasurable hf.aestronglyMeasurable]
  have he (X : ℕ) : (∑ i ∈ range X, f (classMass (2 * (i + 1)))) / X =
      streamAverage (f ∘ readStream) X := by
    simp [streamAverage, readStream_residues]
  simp_rw [he]
  rw [tendsto_order]
  refine ⟨?_, fun _ h ↦ eventual_upper hf h⟩
  intro b hb
  have h : (∫ ω, -f (readStream ω) ∂streamLaw) < -b := by
    rw [integral_neg]; exact neg_lt_neg hb
  filter_upwards [eventual_upper (f := fun x ↦ -f x) hf.neg h] with X hX
  simpa [streamAverage, sum_neg_distrib, neg_div] using hX

end RokickiConstant.EvenSquares
