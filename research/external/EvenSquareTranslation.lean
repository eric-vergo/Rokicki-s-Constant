/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.external.EvenSquareProduct

/-! # Disjoint translations in the product of the prime residue rings -/

open MeasureTheory ProbabilityTheory Finset
namespace RokickiConstant.EvenSquares

private theorem coordinate_shift (i : ℕ) (a : ZMod (base i)) :
    (coordinate i).map (· + a) = coordinate i := by
  have hb : Function.Bijective (fun x ↦ x + a) := (Equiv.addRight a).bijective
  ext S hs
  have hm := measurable_of_countable (fun x ↦ x + a)
  rw [Measure.map_apply hm hs, coordinate, uniformOn_univ, uniformOn_univ,
    Measure.count_apply (hm hs), Measure.count_apply hs, Set.encard_preimage_of_bijective hb]

private theorem shift_measurable (v : Stream) : Measurable (fun ω : Stream ↦ ω + v) :=
  measurable_pi_lambda _ fun i ↦
    (measurable_of_countable (fun x ↦ x + v i)).comp (measurable_pi_apply i)

theorem stream_shift (v : Stream) : streamLaw.map (· + v) = streamLaw := by
  have he := Measure.infinitePi_map_pi coordinate
    (f := fun i x ↦ x + v i) (fun _ ↦ measurable_of_countable _)
  simp_rw [coordinate_shift] at he
  exact he

/-- If all nontrivial translations of an event supported on coordinate zero
are contained in B, the measure of B pays for p−1 disjoint copies. -/
theorem disjoint_shifts {i : ℕ} {A B : Set Stream} (hA : MeasurableSet A)
    (hz : ∀ ω ∈ A, ω i = 0)
    (hB : ∀ τ : Stream, τ i ≠ 0 → (∃ ω ∈ A, ∀ j, j ≠ i → τ j = ω j) → τ ∈ B) :
    ((base i : ℝ) - 1) * streamLaw.real A ≤ streamLaw.real B := by
  classical
  let D := (univ : Finset (ZMod (base i))).erase 0
  let v (a : ZMod (base i)) : Stream := Pi.single i a
  let E (a : ZMod (base i)) := (fun τ : Stream ↦ τ + v a) ⁻¹' A
  have he (a) : streamLaw.real (E a) = streamLaw.real A := by
    rw [Measure.real, Measure.real, show E a = _ from rfl,
      ← Measure.map_apply (shift_measurable (v a)) hA, stream_shift]
  have hzero {a} {τ} (h : τ ∈ E a) : τ i + a = 0 := by
    simpa [v] using hz (τ + v a) h
  have hd : Set.PairwiseDisjoint (↑D) E := by
    intro a _ b _ hab
    exact Set.disjoint_left.mpr fun _ ha hb ↦ hab (add_left_cancel
      ((hzero ha).trans (hzero hb).symm))
  have hs : (⋃ a ∈ D, E a) ⊆ B := by
    intro τ h
    obtain ⟨a, ha, he⟩ := Set.mem_iUnion₂.mp h
    have hne := (mem_erase.mp ha).1
    apply hB τ
    · intro h
      exact hne (by simpa [h] using hzero he)
    · refine ⟨τ + v a, he, fun j hj ↦ ?_⟩
      simp [v, hj]
  have hu := measureReal_mono (μ := streamLaw) hs
  rw [measureReal_biUnion_finset hd (fun a _ ↦ (shift_measurable (v a)) hA)] at hu
  simp_rw [he] at hu
  rw [sum_const, nsmul_eq_mul, show D.card = base i - 1 by simp [D, ZMod.card],
    Nat.cast_sub (base_prime i).one_lt.le, Nat.cast_one] at hu
  exact hu

end RokickiConstant.EvenSquares
