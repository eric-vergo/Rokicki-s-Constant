/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
-/
import research.CrossBaseOppositeGrid
import research.external.CrossBaseRelations
import RokickiConstant.General.GeneratingSeries

/-! # Complementary rotations for the prime digit stream -/

namespace RokickiConstant.External

/-- A negating rotation away from a factor of three forces a denominator dividing fifteen,
with no restriction on the order of four or the numerator. -/
theorem three_mul_add_sub_digitSeries_fourth_opposite {N Q : ℕ}
    (hN : 0 < N) (hQ : 0 < Q) (hd : Q ∣ 3 * (4 ^ N + 1)) (t : ℕ) (A : ℤ)
    (he : 3 * Real.rokickiConstant + (digitSeries (4 : ℂ)⁻¹).re = A / (2 ^ t * Q) ∨
      3 * Real.rokickiConstant - (digitSeries (4 : ℂ)⁻¹).re = A / (2 ^ t * Q)) :
    (Q : ℤ) ∣ 15 * A := by
  let r : ℚ := A / (2 ^ t * Q)
  have hr : (r : ℝ) = A / (2 ^ t * Q) := by simp [r]
  obtain ⟨B, hB⟩ := hd
  have hB' : 3 * ((4 : ℝ) ^ N + 1) = Q * B := by exact_mod_cast hB
  have hQ' : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hg : ∃ z : ℤ, (2 : ℝ) ^ t * (3 * (4 ^ N + 1)) * r = z := by
    refine ⟨A * B, ?_⟩
    rw [hr, hB']
    push_cast
    field_simp
  rw [← show ((4 : ℕ) : ℂ) = 4 by norm_num, digitSeries_inv_natCast, Complex.ofReal_re] at he
  obtain ⟨z, hz⟩ := CrossBase.CoprimeGrid.oppositeRestriction_proof
    Real.rokickiDigit N t r hN Real.rokickiDigit_le_one
    ((consecutivePrimesRuns_four (.inl rfl)).exists_forall_lt_rokickiDigit_eq
      fun _ ↦ Real.rokickiDigit_eq_zero_iff)
    ((consecutivePrimesRuns_four (.inr rfl)).exists_forall_lt_rokickiDigit_eq
      fun _ ↦ Real.rokickiDigit_eq_one_iff) hg (by
        simpa only [hr, binaryTail_zero, expansionTail_zero, Real.rokickiConstant,
          Real.rokickiConstantBase] using he)
  rw [hr] at hz
  field_simp at hz
  exact ⟨z, by exact_mod_cast (show (15 : ℝ) * A = Q * z by linarith)⟩

/-- In particular, no reduced odd denominator of 196611 occurs. -/
theorem three_mul_add_sub_digitSeries_fourth_ne_denominator_196611 (t : ℕ) {A : ℤ}
    (hA : ¬ 65537 ∣ A) :
    3 * Real.rokickiConstant + (digitSeries (4 : ℂ)⁻¹).re ≠ A / (2 ^ t * 196611) ∧
    3 * Real.rokickiConstant - (digitSeries (4 : ℂ)⁻¹).re ≠ A / (2 ^ t * 196611) := by
  have h := three_mul_add_sub_digitSeries_fourth_opposite
    (N := 8) (Q := 196611) (by decide) (by decide) (by decide) t A
  push_cast at h
  constructor
  · intro he
    have := h (.inl he)
    omega
  · intro he
    have := h (.inr he)
    omega

end RokickiConstant.External

#print axioms RokickiConstant.External.three_mul_add_sub_digitSeries_fourth_opposite
#print axioms RokickiConstant.External.three_mul_add_sub_digitSeries_fourth_ne_denominator_196611
