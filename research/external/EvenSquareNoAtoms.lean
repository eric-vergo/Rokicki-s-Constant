/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.external.EvenSquareInsertion
import research.external.EvenSquareTranslation
import research.external.EvenSquareEnvelope
import research.external.EvenSquareConcentration

/-! # No atoms in the actual limiting law -/

open MeasureTheory Finset Filter Topology
namespace RokickiConstant.EvenSquares

private theorem bounded_measurable (K : ℕ) : MeasurableSet (boundedCharge K) := by
  have hc (i) : Measurable (charge i) :=
    Measurable.ite ((measurable_pi_apply _) (measurableSet_singleton _))
      measurable_const measurable_const
  rw [boundedCharge, Set.ofPred_forall]
  exact MeasurableSet.iInter fun n ↦ measurableSet_le (Finset.measurable_fun_sum _
    (fun i _ ↦ hc i)) measurable_const

private theorem missed_upper {A : Set Stream} (ha : MeasurableSet A) {K : ℕ}
    (hK : A ⊆ boundedCharge K) {x : ℝ} (hx : ∀ ω ∈ A, readStream ω = x)
    {n i : ℕ} (hi : n ≤ i) :
    streamLaw.real (missed A i) ≤ 2 * streamLaw.real (excess x n) * (oddPrime i : ℝ)⁻¹ := by
  have hh : ((oddPrime i : ℝ) - 1) * streamLaw.real (missed A i) ≤
      streamLaw.real (excess x n) := by
    apply disjoint_shifts (i := i + 1) (missed_measurable ha i)
    · intro ω h
      by_contra hn
      exact h.2 (Or.inl hn)
    · rintro τ hτ ⟨ω, hw, he⟩
      refine ⟨?_, ω, hx ω hw.1, ?_⟩
      · rw [← hx ω hw.1]
        exact restore_ne (hK hw.1) hw.2 (keep_restore hw.2 hτ he)
      · funext j
        have := mem_range.mp j.property
        exact (he j.val (by omega)).symm
  have hp : (2 : ℝ) ≤ oddPrime i := by exact_mod_cast (prime_oddPrime i).two_le
  rw [← div_eq_mul_inv, le_div_iff₀ (by linarith)]
  nlinarith [measureReal_nonneg (μ := streamLaw) (s := missed A i)]

private theorem null_fiber_part (K : ℕ) (x : ℝ) :
    streamLaw (boundedCharge K ∩ {ω | readStream ω = x}) = 0 := by
  let A := boundedCharge K ∩ {ω | readStream ω = x}
  have ha : MeasurableSet A :=
    (bounded_measurable K).inter (readStream_measurable (measurableSet_singleton x))
  change streamLaw A = 0
  rw [← measureReal_eq_zero_iff]
  by_contra hn
  have hp := lt_of_le_of_ne measureReal_nonneg (Ne.symm hn)
  have he : 0 < streamLaw.real A / 8 := by positivity
  obtain ⟨n, hε⟩ := ((excess_zero x).eventually (gt_mem_nhds he)).exists
  obtain ⟨S, hs, ht⟩ := large_expected n (6 / streamLaw.real A)
  have hm : 0 < expected S := lt_trans (by positivity) ht
  have hu : ∑ i ∈ S, streamLaw.real (missed A i) ≤
      2 * streamLaw.real (excess x n) * expected S := by
    rw [expected, mul_sum]
    exact sum_le_sum fun i hi ↦ missed_upper ha (fun _ h ↦ h.1)
      (fun _ h ↦ h.2) (hs i hi)
  rw [div_lt_iff₀ hp] at ht
  nlinarith [missed_lower ha S hm, mul_lt_mul_of_pos_right hε hm]

/-- A fixed real value has zero probability, including every individual finite
exponent's limiting class-three probability. -/
theorem biasMeasure_noAtoms : NullSingletonClass biasMeasure := by
  constructor
  intro x
  rw [biasMeasure, Measure.map_apply readStream_measurable (measurableSet_singleton x)]
  have he : ∀ᵐ ω ∂streamLaw, ∃ K, ω ∈ boundedCharge K := by
    filter_upwards [summable_charge] with ω hω
    obtain ⟨K, hK⟩ := exists_nat_gt (∑' i, charge i ω)
    exact ⟨K, fun n ↦ (hω.sum_le_tsum (range n) (fun i _ ↦ charge_nonneg i ω)).trans hK.le⟩
  have hf : ∀ᵐ ω ∂streamLaw, ∀ K, ¬ (ω ∈ boundedCharge K ∧ readStream ω = x) := by
    rw [ae_all_iff]
    intro K
    rw [ae_iff]
    simp only [not_not]
    exact null_fiber_part K x
  refine measure_mono_null ?_ (ae_iff.mp (he.and hf))
  intro ω hw h
  obtain ⟨K, hK⟩ := h.1
  exact h.2 K ⟨hK, hw⟩

/-- Almost every sample is transcendental, avoids the countable set of finite
exponent values, and has the same binary normality status as the original constant. -/
theorem typical_sample :
    ∀ᵐ x ∂biasMeasure, SparseDeletion.primeSample x ∧ Transcendental ℚ x ∧
      (∀ b : ℕ, x ≠ classMass b) ∧ (x.IsNormal 2 ↔ Real.rokickiConstant.IsNormal 2) := by
  let _ := biasMeasure_noAtoms
  filter_upwards [ae_primeSample, (Algebraic.countable ℚ ℝ).ae_notMem biasMeasure,
    (Set.countable_range classMass).ae_notMem biasMeasure] with x hx ha hm
  exact ⟨hx, ha, fun b he ↦ hm ⟨b, he.symm⟩, sparse_normal hx⟩

end RokickiConstant.EvenSquares
