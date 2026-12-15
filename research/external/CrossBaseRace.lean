/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseRace
import research.external.CrossBaseCoprimeGrid

/-! # Predicting constant triples from the original prime race -/

namespace RokickiConstant.External

/-- A fifteenths intercept requires two distinct residues of the prime-race lead
to recognize every sufficiently late constant triple at a doubled index. -/
theorem three_mul_add_sub_digitSeries_fourth_race (t : ℕ) (A : ℤ)
    (he : 3 * Real.rokickiConstant + (digitSeries (4 : ℂ)⁻¹).re = A / (2 ^ t * 15) ∨
      3 * Real.rokickiConstant - (digitSeries (4 : ℂ)⁻¹).re = A / (2 ^ t * 15)) :
    ∃ r u : ℤ, r % 3 ≠ u % 3 ∧ ∀ i, t ≤ 2 * i →
      (Real.rokickiDigit (2 * i) = Real.rokickiDigit (2 * i + 1) ∧
        Real.rokickiDigit (2 * i + 1) = Real.rokickiDigit (2 * i + 2) ↔
        primeRaceLead i % 3 = (if i % 2 = 0 then r else u) % 3) := by
  simp only [primeRaceLead_eq_sum_rokickiDigit]
  have hn := three_mul_add_sub_digitSeries_fourth_fifteenths_numerator t A
  rw [← show ((4 : ℕ) : ℂ) = 4 by norm_num, digitSeries_inv_natCast, Complex.ofReal_re] at he hn
  rcases he with he | he
  · refine CrossBase.Sync.fifteenthsRace_proof _ (-1) A t Real.rokickiDigit_le_one
      (.inr rfl) ?_ ?_
    · rw [binaryTail_zero, expansionTail_zero]
      unfold Real.rokickiConstant Real.rokickiConstantBase at he
      push_cast
      linarith
    · simpa [sub_eq_add_neg, mul_comm] using hn.1 he
  · refine CrossBase.Sync.fifteenthsRace_proof _ 1 A t Real.rokickiDigit_le_one
      (.inl rfl) ?_ ?_
    · rw [binaryTail_zero, expansionTail_zero]
      unfold Real.rokickiConstant Real.rokickiConstantBase at he
      push_cast
      linarith
    · simpa [mul_comm] using hn.2 he

end RokickiConstant.External

#print axioms RokickiConstant.External.three_mul_add_sub_digitSeries_fourth_race
