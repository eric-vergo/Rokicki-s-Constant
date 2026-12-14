/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.external.EvenSquareStream

/-! # Measurability of the deletion map on the product of residue rings -/

open MeasureTheory Finset
namespace RokickiConstant.EvenSquares

theorem measurable_initial_set {n : ℕ} {S : Set Stream}
    (h : ∀ ω τ, initial n ω = initial n τ → ω ∈ S → τ ∈ S) : MeasurableSet S := by
  have he : S = initial n ⁻¹' (initial n '' S) :=
    Set.Subset.antisymm (Set.subset_preimage_image _ _) (by
      rintro τ ⟨ω, hw, he⟩
      exact h ω τ he hw)
  rw [he]
  exact initial_measurable n (Set.toFinite _).measurableSet

private theorem index_event (i q : ℕ) (hq : q ≠ 0) :
    MeasurableSet {ω : Stream | Nat.nth (keep ω) i = q} := by
  classical
  apply measurable_initial_set (n := q + 1)
  intro ω τ he h
  change Nat.nth (keep ω) i = q at h
  have hi : ∀ hf : (Set.ofPred (keep ω)).Finite, i < hf.toFinset.card := by
    intro hf
    by_contra! hn
    exact hq (h.symm.trans (Nat.nth_eq_zero.mpr (Or.inr ⟨hf, hn⟩)))
  have hc : Nat.count (keep τ) q = Nat.count (keep ω) q := by
    rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
    congr 1
    exact filter_congr fun r hr ↦ keep_congr he.symm ((mem_range.mp hr).trans (Nat.lt_succ_self q))
  have hn := Nat.count_nth hi
  rw [h] at hn
  have hk := Nat.nth_mem i hi
  rw [h] at hk
  change Nat.nth (keep τ) i = q
  rw [← hn, ← hc, Nat.nth_count ((keep_congr he (Nat.lt_succ_self q)).mp hk)]

theorem index_measurable (i : ℕ) : Measurable (fun ω : Stream ↦ Nat.nth (keep ω) i) := by
  apply measurable_to_countable'
  intro q
  by_cases h : q = 0
  · subst q
    have he : (fun ω : Stream ↦ Nat.nth (keep ω) i) ⁻¹' {0} =
        (⋃ n : ℕ, {ω : Stream | Nat.nth (keep ω) i = n + 1})ᶜ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_iUnion,
        Set.mem_ofPred_eq]
      exact ⟨fun h ⟨n, hn⟩ ↦ by omega, fun h ↦ by
        by_contra hn
        exact h (Nat.exists_eq_add_one_of_ne_zero hn)⟩
    rw [he]
    exact (MeasurableSet.iUnion fun n ↦ index_event i (n + 1) (by omega)).compl
  · exact index_event i q h

theorem readStream_measurable : Measurable readStream := by
  unfold readStream binaryTail
  apply Measurable.tsum
  intro i
  exact (measurable_of_countable (fun j ↦ (Real.rokickiDigit j : ℝ) / 2 ^ (i + 1))).comp
    (index_measurable (0 + i))

/-- The candidate distribution on the unit interval. -/
noncomputable def biasMeasure : Measure ℝ := streamLaw.map readStream

instance : IsProbabilityMeasure biasMeasure :=
  Measure.isProbabilityMeasure_map readStream_measurable.aemeasurable

theorem biasMeasure_unit : biasMeasure (Set.Icc 0 1) = 1 := by
  rw [biasMeasure, Measure.map_apply readStream_measurable measurableSet_Icc,
    Set.eq_univ_iff_forall.mpr (show ∀ ω, ω ∈ readStream ⁻¹' Set.Icc 0 1 from readStream_mem),
    measure_univ]

end RokickiConstant.EvenSquares
