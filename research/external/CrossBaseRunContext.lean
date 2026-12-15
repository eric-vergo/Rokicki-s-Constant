/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseRunContext
import research.external.CrossBaseCoprimeGrid

/-! # Rigidity of the digits before prime runs -/

namespace RokickiConstant.External

/-- Under either fifteenths relation, two sufficiently long and late runs
of the same constant or alternating pattern have equal left contexts. -/
theorem three_mul_add_sub_digitSeries_fourth_run_context (t : ℕ) (A : ℤ)
    (he : 3 * Real.rokickiConstant + (digitSeries (4 : ℂ)⁻¹).re = A / (2 ^ t * 15) ∨
      3 * Real.rokickiConstant - (digitSeries (4 : ℂ)⁻¹).re = A / (2 ^ t * 15))
    (k n m l : ℕ) (h : CrossBase.runTwo Real.rokickiDigit n l)
    (h' : CrossBase.runTwo Real.rokickiDigit m l) (h₀ : Real.rokickiDigit n = Real.rokickiDigit m)
    (h₁ : Real.rokickiDigit (n + 1) = Real.rokickiDigit (m + 1))
    (hl : 6 * 2 ^ k ≤ l + 3) (ht : (t + 2) * 2 ^ (k + 1) ≤ min n m) :
    ∀ j ≤ 2 ^ k, Real.rokickiDigit (n - j) = Real.rokickiDigit (m - j) := by
  have hn := three_mul_add_sub_digitSeries_fourth_fifteenths_numerator t A
  rw [← show ((4 : ℕ) : ℂ) = 4 by norm_num, digitSeries_inv_natCast, Complex.ofReal_re] at he hn
  rcases he with he | he
  · refine CrossBase.Sync.runContext_proof _ (-1) A t Real.rokickiDigit_le_one
      (.inr rfl) ?_ ?_ k n m l h h' h₀ h₁ hl ht
    · rw [binaryTail_zero, expansionTail_zero]
      unfold Real.rokickiConstant Real.rokickiConstantBase at he
      push_cast
      linarith
    · simpa [sub_eq_add_neg, mul_comm] using hn.1 he
  · refine CrossBase.Sync.runContext_proof _ 1 A t Real.rokickiDigit_le_one
      (.inl rfl) ?_ ?_ k n m l h h' h₀ h₁ hl ht
    · rw [binaryTail_zero, expansionTail_zero]
      unfold Real.rokickiConstant Real.rokickiConstantBase at he
      push_cast
      linarith
    · simpa [mul_comm] using hn.2 he

end RokickiConstant.External

#print axioms RokickiConstant.External.three_mul_add_sub_digitSeries_fourth_run_context
