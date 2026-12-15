/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseSync
import research.external.CrossBaseCoprimeGrid

/-! # Necessary run-start divisibilities at the remaining denominator fifteen -/

namespace RokickiConstant.External

/-- A fifteenths intercept forces constant or alternating runs in the
actual prime digits to start at multiples of successively higher powers
of two, provided the run is long enough and the start is late enough. -/
theorem three_mul_add_sub_digitSeries_fourth_sync (t : ℕ) (A : ℤ)
    (he : 3 * Real.rokickiConstant + (digitSeries (4 : ℂ)⁻¹).re = A / (2 ^ t * 15) ∨
      3 * Real.rokickiConstant - (digitSeries (4 : ℂ)⁻¹).re = A / (2 ^ t * 15))
    (k n l : ℕ) (h : CrossBase.runTwo Real.rokickiDigit n l)
    (hl : 3 * 2 ^ k ≤ l + 3) (ht : (t + 2) * 2 ^ k ≤ n) : 2 ^ k ∣ n := by
  have hn := three_mul_add_sub_digitSeries_fourth_fifteenths_numerator t A
  rw [← show ((4 : ℕ) : ℂ) = 4 by norm_num, digitSeries_inv_natCast, Complex.ofReal_re] at he hn
  rcases he with he | he
  · refine CrossBase.Sync.fifteenthsSync_proof _ (-1) A t Real.rokickiDigit_le_one
      (.inr rfl) ?_ ?_ k n l h hl ht
    · rw [binaryTail_zero, expansionTail_zero]
      unfold Real.rokickiConstant Real.rokickiConstantBase at he
      push_cast
      linarith
    · simpa [sub_eq_add_neg, mul_comm] using hn.1 he
  · refine CrossBase.Sync.fifteenthsSync_proof _ 1 A t Real.rokickiDigit_le_one
      (.inl rfl) ?_ ?_ k n l h hl ht
    · rw [binaryTail_zero, expansionTail_zero]
      unfold Real.rokickiConstant Real.rokickiConstantBase at he
      push_cast
      linarith
    · simpa [mul_comm] using hn.2 he

end RokickiConstant.External

#print axioms RokickiConstant.External.three_mul_add_sub_digitSeries_fourth_sync
