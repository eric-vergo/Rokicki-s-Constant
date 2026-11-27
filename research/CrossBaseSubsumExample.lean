/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseSubsumPeriod
import research.CrossBaseSubsumUniqueness

/-! # Nonperiodic binary representations of rational cross-base differences -/

namespace RokickiConstant.CrossBase

/-- The only binary word realizing the difference at this rational offset has
no positive eventual period. -/
theorem existsUnique_nonperiodic_difference_eq_fortyThreeThirtieths :
    ∃! d : ℕ → ℕ, (∀ n, d n ≤ 1) ∧
      3 * binaryTail d 0 - expansionTail 4 d 0 = 43 / 30 ∧
      ∀ H : ℕ, 0 < H → ¬ Function.EventuallyPeriodic d H := by
  obtain ⟨d, ⟨hd, he⟩, hu⟩ := uniqueFortyThreeThirtieths_proof
  exact ⟨d, ⟨hd, he, fun _ ↦ not_eventuallyPeriodic_of_difference_eq_fortythree_thirtieths hd he⟩,
    fun e h ↦ hu e ⟨h.1, h.2.1⟩⟩

/-- Each point of the full subsum interval with odd dyadic denominator exponent
is realized, and every realizing binary word is nonperiodic. -/
theorem exists_nonperiodic_of_odd_dyadic_difference {x : ℝ} (hx : x ∈ Set.Icc 0 (8 / 3))
    {u Q : ℕ} {A : ℤ} (hQ : Odd Q) (hA : Odd A)
    (h : ((2 : ℝ) ^ (2 * u + 1) * Q) * x = A) :
    ∃ d : ℕ → ℕ, (∀ n, d n ≤ 1) ∧ 3 * binaryTail d 0 - expansionTail 4 d 0 = x ∧
      ∀ H : ℕ, 0 < H → ¬ Function.EventuallyPeriodic d H := by
  obtain ⟨d, hd, he⟩ := fullDifferenceInterval_proof x hx
  exact ⟨d, hd, he, fun _ ↦ not_eventuallyPeriodic_of_odd_dyadic_difference hd hQ hA (he ▸ h)⟩

end RokickiConstant.CrossBase

#print axioms RokickiConstant.CrossBase.existsUnique_nonperiodic_difference_eq_fortyThreeThirtieths
#print axioms RokickiConstant.CrossBase.exists_nonperiodic_of_odd_dyadic_difference
